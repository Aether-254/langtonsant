import RelaySpan

/-!
# Only one finite family of anchored shapes remains

A failure of strict uniformity at the first unproved cardinality
has a full-prefix witness on an ordered growth. In particular we
may test one deficit per such board and shape. The boards in this
compactness test need not have finite support.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

variable {s t : State} {A B : List Point} {m a b K : Nat}

theorem same (he : ∀ z, z∈A ↔ z∈B) (s : State) (n : Nat) :
    inside A s n = inside B s n := by
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  simp [he]

theorem reorder (hv : Valid m a b K) (hb : 0<b)
    (hl : A.length≤m+1) (hu : Full A t a b) :
    ∃ B, Growth t.pos (cutoff b K) B ∧ B.length=m+1 ∧ Full B t a b := by
  obtain ⟨i,_,hi,_⟩ := hu.late hb 0 K 1
  have hm : m<A.length := Nat.lt_of_not_ge (fun hh => Nat.not_lt_of_ge (hv t A hh i) hi)
  have ht : Tall A t a b 1 := fun n _ => hu n
  obtain ⟨B,hg,he,hw⟩ := (excess hv hb hl hi).order (ht.start hb (by decide))
  exact ⟨B,hg,by omega,fun n => by rw [←same hw];exact hu n⟩

theorem growth_iff (hv : Valid m a b K) (hb : 0<b) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ B, Growth t.pos (cutoff b K) B → B.length=m+1 →
        Deficit B t a b := by
  constructor
  · intro h t hc B hg hl
    exact (deficit_iff hb).mp h t hc B (Nat.le_of_eq hl) hg.nodup
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,A,hc,hl,_,hu⟩ := (no_uniform hb).mp hn
    obtain ⟨B,hg,he,hw⟩ := reorder hv hb hl hu
    obtain ⟨n,hn⟩ := h t hc B hg he
    exact Nat.not_lt_of_ge (hw n) hn

theorem growth_echo_iff (hv : Valid m a b K) (hb : 0<b) :
    Along s (m+1) a b ↔
      ∀ t, Canonical t → Echo s t → ∀ B, Growth t.pos (cutoff b K) B →
        B.length=m+1 → Deficit B t a b := by
  constructor
  · intro h t hc hs B hg hl
    exact (echo_deficit_iff hb).mp h t hc hs B (Nat.le_of_eq hl) hg.nodup
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,A,hc,hs,hl,_,hu⟩ := (no_along hb).mp hn
    obtain ⟨B,hg,he,hw⟩ := reorder hv hb hl hu
    obtain ⟨n,hn⟩ := h t hc hs B hg he
    exact Nat.not_lt_of_ge (hw n) hn

theorem growth_mild_iff (hv : Valid m a b K) (hb : 0<b) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ B, Growth t.pos (cutoff b K) B → B.length=m+1 →
        Mild B t a b := by
  constructor
  · intro h t hc B hg hl
    exact (mild_iff hb).mp h t hc B (Nat.le_of_eq hl) hg.nodup
  · intro h
    apply (growth_iff hv hb).mpr
    intro t hc B hg hl
    apply Classical.byContradiction
    intro hn
    have hu : Full B t a b := fun n => Nat.le_of_not_gt (fun he => hn ⟨n,he⟩)
    obtain ⟨C,hC⟩ := h t hc B hg hl
    obtain ⟨i,_,hi,_⟩ := hu.late hb 0 C 1
    exact Nat.not_lt_of_ge (hC i) hi

theorem obstruction (hv : Valid m a b K) (hb : 0<b) (hn : ¬Uniform (m+1) a b) :
    ∃ t B, Canonical t ∧ Growth t.pos (cutoff b K) B ∧ B.length=m+1 ∧ Full B t a b ∧
      (∀ U L r, ∃ i>U, b*i+L<a*inside B t i ∧ inside B (run t i) r=0) ∧
      ∀ P Q, Part B P Q → P.length≤m → Q.length≤m → ∀ n,
        gain b K*n ≤ toll m a b K*(2*(freq B P Q (2*stepSize b K) t n+1)) ∧
        gain b K*n ≤ toll m a b K*(both B P Q (stepSize b K) t n+1) := by
  obtain ⟨t,A,hc,hl,_,hu⟩ := (no_uniform hb).mp hn
  obtain ⟨B,hg,he,hw⟩ := reorder hv hb hl hu
  exact ⟨t,B,hc,hg,he,hw,hw.late hb,fun _ _ ha hp hq n =>
    ⟨directed_freq hv hb ha hp hq (hw n),both_freq hv hb ha hp hq (hw n)⟩⟩

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
