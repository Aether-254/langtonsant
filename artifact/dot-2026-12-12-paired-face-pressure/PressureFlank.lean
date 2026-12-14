import PressurePairs

/-! # Across a saturated two-lane face -/

namespace LangtonsAnt.RankPorts.Pressure
open Peek

def Split (x : Shape) := (x.i=0 ∧ x.v=0) ∨ (x.u=0 ∧ x.j=0)

private theorem lane_lo {p : Bool} {i o a b : Nat} (h : laneOK p i o a b = true) (hf : i = 0 ∨ o = 0) :
    i + a = o + b ∧ i+2*o ≤ a+bit p := by
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  unfold bit
  omega

private theorem tight {p : Bool} {x y : Shape} (hx : valid x) (hc : Split x)
    (h : compatible p x y = true) (hy : total y+2*bit p=3*total x) :
    y.i+bit p=x.i+2*x.u ∧ y.u+bit p=2*x.i+x.u ∧
    y.j+bit p=x.j+2*x.v ∧ y.v+bit p=2*x.j+x.v := by
  unfold valid at hx
  unfold Split at hc
  unfold total at hy
  obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp h
  have := lane_lo hi (by omega)
  have := lane_lo hj (by omega)
  omega

private theorem forced {p : Bool} {i o a b : Nat} (h : laneOK p i o a b = true)
    (he : i = o) : i + bit p ≤ 3*a+1 := by
  have := (lane_ok h).2.2.2
  have : i+a = o+b := by
    simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.1.1.1.1.1
  omega

private theorem total_shift {y : Shape} {p : Bool} (hy : valid (shift p y)) :
    total (shift p y) = total y := by
  cases p <;> simp [valid,shift,total] at hy ⊢ <;> omega

theorem next_odd {x y z : Shape} (hx : valid x) (hc : Split x)
    (h : compatible true x y = true) (k : compatible false (shift true y) z = true)
    (hy : valid (shift true y)) :
    4*total x ≤ total (shift true y)+total z+3 ∧
    (total x%3=0 → 4*total x ≤ total (shift true y)+total z+2) := by
  have hb := saturated h hx hc
  have ht := profile k hy
  have eq := total_shift hy
  simp [bit] at hb ht
  refine ⟨by omega,?_⟩
  intro hm
  apply Classical.byContradiction
  intro hsmall
  have eqy : total y+2 = 3*total x := by omega
  have eqz : total z+1 = total x := by omega
  have hy' := tight hx hc h (by simpa [bit] using eqy)
  clear hb ht hsmall eq hy
  obtain ⟨ki,kj⟩ := Bool.and_eq_true_iff.mp k
  simp [shift] at ki kj
  simp [bit] at hy'
  unfold total at *
  unfold valid at hx
  unfold Split at hc
  have ti := forced ki (by omega)
  have tj := forced kj (by omega)
  simp [bit] at ti tj
  omega

theorem next_even {x y z : Shape} (hx : valid x) (hc : Split x)
    (h : compatible false x y = true) (k : compatible true (shift false y) z = true)
    (hy : valid (shift false y)) :
    4*total x ≤ total (shift false y)+total z ∧
    (4*total x = total (shift false y)+total z → total x%3=0) := by
  have hb := saturated h hx hc
  have ht := profile k hy
  have eq := total_shift hy
  simp [bit] at hb ht
  refine ⟨by omega,?_⟩
  intro hm
  have eqy : total y = 3*total x := by omega
  have eqz : total z = total x := by omega
  have hy' := tight hx hc h (by simpa [bit] using eqy)
  clear hb ht hm eq hy
  obtain ⟨ki,kj⟩ := Bool.and_eq_true_iff.mp k
  simp [shift] at ki kj
  simp [bit] at hy'
  unfold total at *
  unfold valid at hx
  unfold Split at hc
  have ti := forced ki (by omega)
  have tj := forced kj (by omega)
  simp [bit] at ti tj
  omega

end LangtonsAnt.RankPorts.Pressure
