import ShapeCandidates

/-! The standard-highway check merely compares two finite periodic
read words. Every accepted spatial candidate has a finite realization;
thus a negative classification is a genuine nonstandard example. -/

namespace LangtonsAnt.Oblique.Test
open DiagonalStrip

variable {s : State} {g : Shape} {N : Nat} {bits : List Bool}

def standard (bits : List Bool) := (List.range bits.length).any fun a =>
  (List.range (104*bits.length)).all fun n => cyclicBits bits (a+n) == certifiedColor n

def classify (g : Shape) (N : Nat) := (candidates g N).all standard

theorem standard_iff :
    standard bits = true ↔ ∃ a < bits.length,
      ∀ n < 104*bits.length, cyclicBits bits (a+n) = certifiedColor n := by
  simp [standard,List.any_eq_true,List.all_eq_true]

theorem standard_tail {t : Nat} (hr : ∀ n, readColor s (t+n) = certifiedColor n) :
    EventuallyStandard s := by
  let u := run s t
  let v := normalize u.dir u.pos u
  have he (n : Nat) : readColor v n = standardColor n := by
    rw [show readColor v n = readColor u n from normalize_readColor _ _ _ _,
      standardColor_eq_certifiedColor]
    simpa only [u,readColor,run_add] using hr n
  obtain ⟨hp,hd⟩ := normal_pose u
  have hv : EventuallyStandard v :=
    ⟨0,(-2,-2),by simp [DiagonalDrift],standard_reads_highway hp hd he⟩
  have hu := hv.pose u.dir u.pos
  rw [show pose u.dir u.pos v = u from pose_normalize _ _ _] at hu
  exact EventuallyStandard.of_run hu

theorem classify_iff (hc : canPump g N) :
    classify g N = true ↔ ∀ s : State, FiniteSupport s.board → Fits g s → EventuallyStandard s := by
  rw [classify,List.all_eq_true]
  constructor
  · intro h s hf hs
    obtain ⟨t,b,hb,hr⟩ := extract hc hf hs
    obtain ⟨a,_,ha⟩ := standard_iff.mp (h b hb)
    have hp := (accepted_iff.mp (List.mem_filter.mp hb).2).1
    apply standard_tail (t := t+a)
    intro n
    have he := finite_word_standard_extends (a := a) (w := cyclicBits b) hp
      (fun j hj => by simpa only [cyclicBits,Nat.mod_mod] using ha j hj) n
    rw [Nat.add_assoc,hr]
    simpa only [cyclicBits,Nat.mod_mod] using he
  · intro h b hb
    obtain ⟨s,_,hf,_,_,hs,hr⟩ := realize hb
    obtain ⟨T,v,_,hh⟩ := h s hf hs
    have hp := (accepted_iff.mp (List.mem_filter.mp hb).2).1
    refine standard_iff.mpr ⟨T%b.length,Nat.mod_lt _ hp,fun n _ => ?_⟩
    have he := hh.2 n
    rw [hr,standardColor_eq_certifiedColor] at he
    simpa only [cyclicBits,Nat.add_mod,Nat.mod_mod] using he

theorem classify_suffix_iff (hc : canPump g N) :
    classify g N = true ↔ ∀ s : State, FiniteSupport s.board →
      (∃ T, Fits g (run s T)) → EventuallyStandard s := by
  rw [classify_iff hc]
  constructor
  · rintro h s hf ⟨T,ht⟩
    exact EventuallyStandard.of_run (h _ (finiteSupport_run s hf T) ht)
  · intro h s hf hs
    exact h s hf ⟨0,hs⟩

end LangtonsAnt.Oblique.Test
