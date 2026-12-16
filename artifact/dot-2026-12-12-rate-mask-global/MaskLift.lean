import MaskShadow

/-!
# A full block of drift mass rules out every extra mark after the first period
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

open Span

variable {v z : View} {T U P q n : Nat} {f : FiniteState} {w : Point}

theorem contained (hp : ∀ n, v.front (U+n) → z.front n) (n P : Nat) :
    (events v.s v.a v.b v.c v.d (U+n) P).Sublist (events z.s z.a z.b z.c z.d n P) := by
  have hh : (events v.s v.a v.b v.c v.d (U+n) P).filter (fun i => lamp z (n+i))=
      events v.s v.a v.b v.c v.d (U+n) P := by
    apply List.filter_eq_self.mpr
    intro i hi
    apply hp
    rw [←Nat.add_assoc]
    exact (List.mem_filter.mp hi).2
  rw [←hh]
  exact List.filter_sublist.filter _

theorem exhausted (hp : 0<P) (hh : ∀ n, v.front (U+n) → z.front n)
    (hc : count z n P≤count v (U+n) P) :
    lamp z n=lamp v (U+n) := by
  have hs := contained hh n P
  have he := hs.eq_of_length (Nat.le_antisymm hs.length_le hc)
  have hm := congrArg (fun l : List Nat => 0∈l) he
  simp only [events,List.mem_filter,List.mem_range,hp,true_and,Nat.add_zero] at hm
  exact Bool.eq_iff_iff.mpr (iff_of_eq hm.symm)

theorem Copy.exact (hc : Copy (run v.s U) f.toState) (hl : v.Legit)
    (h : HighwayFrom v.s U P w) (hp : 0<P)
    (ht : T≤U) (hq : 0<q) (hs : SignalCycle v.s v.a v.b v.c v.d T q) (hn : P≤n) :
    lamp (boxed f) n=lamp v (U+n) := by
  apply exhausted hp (hc.positive hl)
  rw [observed_mass h hq (by omega) hs]
  have he := (capacity (v:=boxed f) (hc.highway h) (t:=n-P) (Nat.zero_le _)).1
  rwa [Nat.sub_add_cancel hn] at he

theorem Copy.repeat (hc : Copy (run v.s U) f.toState)
    (hr : ∀ n, readColor v.s (U+n)=readColor v.s (U+n+P)) :
    ∀ n, readColor f.toState n=readColor f.toState (n+P) := by
  intro n
  rw [←hc.color,←hc.color]
  have he := hr n
  unfold readColor at *
  rwa [Nat.add_assoc,run_add v.s U,run_add v.s U] at he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.contained
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.exhausted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Copy.exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Copy.repeat
