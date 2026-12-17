import NoisyUpper

/-!
# Exact weighted asymptotic optimization over single periodic candidates
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel

variable {s : State} {z : Box} {v : Point} {u w : Nat → Bool}
  {T P d r : Nat} {a : Weights}

theorem floor_le (hh : HighwayFrom s T P v) (hp : 0<P)
    (hw : Cycle w P) (hf : Floor s a v P w d) (hr : Budget s z a w P r) : d≤r := by
  obtain ⟨M,hM⟩ := uniform hh hp z
  obtain ⟨K,hK⟩ := hr
  let k := K+(M+2)*d+1
  obtain ⟨t,p,he⟩ := hK k
  have hg := hM a w d hw hf k t p
  apply Nat.le_of_not_gt
  intro h
  have hm := Nat.mul_le_mul_left k (show r+1≤d by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  have hk : k=K+(M+2)*d+1 := rfl
  omega

theorem budget_iff (hh : HighwayFrom s T P v) (hp : 0<P)
    (hw : Cycle w P) (z : Box) (a : Weights) (r : Nat) :
    Budget s z a w P r ↔ ∃ u, Member s u ∧ quote a v P w u≤r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hf : Floor s a v P w (r+1) :=
      fun u hu => Nat.lt_of_not_ge (fun hg => hn ⟨u,hu,hg⟩)
    have := floor_le hh hp hw hf h
    omega
  rintro ⟨u,hu,hg⟩
  exact (achieve hh hp hw hu hg z).relax

theorem outer_iff (hh : HighwayFrom s T P v) (hp : 0<P)
    (hw : Cycle w P) (z : Box) (a : Weights) (r : Nat) :
    Outer s z a w P r ↔ ∃ u, Member s u ∧ quote a v P w u≤r := by
  constructor
  · exact fun h => (budget_iff hh hp hw z a r).mp h.relax
  rintro ⟨u,hu,hg⟩
  exact achieve hh hp hw hu hg z

theorem optimizer (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Cycle w P)
    (hu : Member s u) (hf : Floor s a v P w (quote a v P w u))
    (z : Box) (r : Nat) :
    (Budget s z a w P r ↔ quote a v P w u≤r) ∧
    (Outer s z a w P r ↔ quote a v P w u≤r) := by
  rw [budget_iff hh hp hw,outer_iff hh hp hw]
  have he : (∃ x, Member s x ∧ quote a v P w x≤r) ↔ quote a v P w u≤r :=
    ⟨fun ⟨x,hx,hg⟩ => Nat.le_trans (hf x hx) hg,fun g => ⟨u,hu,g⟩⟩
  exact ⟨he,he⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.floor_le
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.budget_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.outer_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.optimizer
