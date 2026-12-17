import CostUpper

/-!
# Sharp integer coefficient of a linear raw-distance budget
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

variable {s : State} {z : Box} {v : Point} {w : Nat → Bool} {T P r : Nat}

theorem necessary (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (h : Rate s z w P r) : mass v≤marks w P+r := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨U,hU⟩ := lower hh hp hw z
  let k := K+U+1
  obtain ⟨t,p,he,hg⟩ := hK k
  have hl := hU k t p he
  apply Nat.le_of_not_gt
  intro hn
  have hm := Nat.mul_le_mul_left k (show marks w P+r+1≤mass v by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hm
  have hk : k=K+U+1 := rfl
  omega

theorem sufficient (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) (h : mass v≤marks w P+r) : OuterRate s z w P r := by
  intro A
  obtain ⟨t,ht,he⟩ := exact_price hh hp hw z A
  refine ⟨t,ht,gap (fronts s z t) z,fun k => ?_⟩
  obtain ⟨p,hp',hm,hg⟩ := he k
  refine ⟨p,hp',hm,?_⟩
  rw [hg]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _

theorem sharp (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) (r : Nat) : Rate s z w P r ↔ mass v-marks w P≤r :=
  ⟨fun h => by have := necessary hh hp hw h;omega,
    fun h => (sufficient hh hp hw z (r:=r) (by omega)).relax⟩

theorem sharp_outer (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) (r : Nat) : OuterRate s z w P r ↔ mass v-marks w P≤r :=
  ⟨fun h => (sharp hh hp hw z r).mp h.relax,
    fun h => sufficient hh hp hw z (by omega)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.necessary
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.sufficient
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.sharp
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.sharp_outer
