import PressureShape

/-! # Through-pair and residue constraints on paired lane faces -/

namespace LangtonsAnt.RankPorts.Pressure
open Peek

private theorem one {p : Bool} {i o a b : Nat} (h : laneOK p i o a b = true) :
    ∃ d u : Nat, d ≤ i ∧ u ≤ a ∧ d + o = i + u ∧
      2*(d+u) ≤ i+a+bit p ∧ i+a+bit p ≤ 2*(d+u) + 1 := by
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  let q := (i+a+bit p)/2
  let d := (q+i-o)/2
  refine ⟨d,q-d,?_⟩
  unfold d q bit
  omega

/-- q is the common number of through visits in either direction.
    Each lane supports at most one unpaired visit. -/
theorem pairs {p : Bool} {x y : Shape} (h : compatible p x y = true)
    (hx : valid x) :
    ∃ q : Nat, q ≤ total x ∧ q ≤ total y ∧
      x.i ≤ x.u+q ∧ x.u ≤ x.i+q ∧
      4*q ≤ total x + total y + 2*bit p ∧
      total x + total y + 2*bit p ≤ 4*q+2 := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d,u,hd,hu,he,hlo,hhi⟩ := one h₀
  obtain ⟨d',u',hd',hu',he',hlo',hhi'⟩ := one h₁
  refine ⟨d+d',?_⟩
  unfold total
  unfold valid at hx
  omega

theorem profile {p : Bool} {x y : Shape} (h : compatible p x y = true)
    (hx : valid x) :
    (total x+total y+2*bit p)%4 ≠ 3 ∧
    total x+2*bit p ≤ 3*total y+2 ∧ total y+2*bit p ≤ 3*total x+2 := by
  obtain ⟨q,_,_,_,_,_,_⟩ := pairs h hx
  omega

/-- With an all-incoming lane paired with an all-outgoing lane, the
    number of through pairs is forced to saturate the incident charge. -/
theorem saturated {p : Bool} {x y : Shape} (h : compatible p x y = true)
    (hx : valid x) (hc : (x.i=0 ∧ x.v=0) ∨ (x.u=0 ∧ x.j=0)) :
    3*total x ≤ total y + 2*bit p ∧ total y + 2*bit p ≤ 3*total x+2 := by
  obtain ⟨q,_,_,_,_,_,_⟩ := pairs h hx
  unfold valid at hx
  unfold total at *
  omega

end LangtonsAnt.RankPorts.Pressure
