import BasinDikeInterior

/-!
# Paying the actual junction values at the end columns

If an inner junction value would increase a required boundary
payment, it requests that boundary peak and forces four visits.
Otherwise the two- and three-visit baseline is sufficient.
Neither statement inspects any exterior low contact.
-/
namespace LangtonsAnt.Basin.Dike
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Levee

variable {s : State} {q : Bool} {x r : Int} {m : Nat}

theorem left (a : Run s q x r m) (h : 2≤m) :
    ∃ k : Nat, Row s q (x+1) (r+2) 1 k ∧
      (if q then 6 else 9) + V s q r (x+1) ≤ 3*(k:Int) := by
  have t := a.tip (t:=x) (by omega) (by omega)
  by_cases e : 0 < V s q r (x+1)
  · have z := status t.limits.2
    rw [show r-x-1=r-(x+1) by omega] at z
    unfold V at e
    have d : Westward s q (x+1) (r-(x+1)) := by
      rcases z with ⟨p,_⟩|⟨p,_⟩|⟨_,p⟩
      · omega
      · omega
      exact p
    have u : Westward s q (x+1) (r-x-1) := by
      rw [show r-x-1=r-(x+1) by omega];exact d
    refine ⟨4,unit (u.four t),?_⟩
    unfold V
    have := Levee.range s q (x+1) (r-(x+1))
    split <;> omega
  refine ⟨_,Weir.baseline a h (t:=x) (by omega) (by omega),?_⟩
  cases q <;> simp only [Weir.cost,Weir.weak,Bool.false_eq_true,ite_false,ite_true] <;>
    split <;> omega

theorem right (a : Run s q x r m) (h : 2≤m) :
    ∃ k : Nat, Row s q (x+m) (r+2) 1 k ∧
      (if q then 9 else 6) - V s q r (x+m-1) ≤ 3*(k:Int) := by
  have t := a.tip (t:=x+m-1) (by omega) (by omega)
  rw [show x+m=x+m-1+1 by omega] -- only the peak column simplifies below
  rw [show x+m-1+1-1=x+m-1 by omega]
  by_cases e : V s q r (x+m-1) < 0
  · have z := status t.limits.1
    unfold V at e
    have d : East s q (x+m-1) (r-(x+m-1)) := by
      rcases z with ⟨_,p⟩|⟨p,_⟩|⟨p,_⟩
      · exact p
      · omega
      omega
    refine ⟨4,unit (d.four t),?_⟩
    unfold V
    have := Levee.range s q (x+m-1) (r-(x+m-1))
    split <;> omega
  refine ⟨_,Weir.baseline a h (t:=x+m-1) (by omega) (by omega),?_⟩
  cases q <;> simp only [Weir.cost,Weir.weak,Bool.false_eq_true,ite_false,ite_true] <;>
    split <;> omega

end LangtonsAnt.Basin.Dike
