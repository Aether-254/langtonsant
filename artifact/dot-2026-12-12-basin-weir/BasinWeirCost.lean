import BasinWeirSpread

/-!
# Cost of a subinterval of peak sites

At most one end of a non-singleton run lacks the previous
three-visit guarantee. Deduct one only in the subinterval
containing this weak end. This makes the cost additive whenever
we remove a complete block of three.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def weak (q : Bool) (x : Int) (m : Nat) := if q then x else x+m-1

def cost (z t : Int) (n : Nat) :=
  if t≤z ∧ z<t+n then 3*n+n/3-1 else 3*n+n/3

variable {s : State} {q : Bool} {x y r z t : Int} {m n : Nat}

theorem add_three (z t : Int) (n : Nat) :
    cost z t (3+n) = cost z t 3 + cost z (t+3) n := by
  unfold cost
  split <;> split <;> split <;> omega

theorem triple_cost (z t : Int) :
    cost z t 3 = cost z t 1 + cost z (t+1) 1 + cost z (t+2) 1 + 1 := by
  unfold cost
  split <;> split <;> split <;> split <;> omega

theorem two_cost (z t : Int) : cost z t 2 = cost z t 1 + cost z (t+1) 1 := by
  unfold cost
  split <;> split <;> split <;> omega

theorem baseline (a : Run s q x r m) (h : 2≤m) (l : x≤t) (u : t<x+m) :
    Row s q (t+1) (r+2) 1 (cost (weak q x m) t 1) := by
  by_cases e : t=weak q x m
  · rw [show cost (weak q x m) t 1=2 by unfold cost;split <;> omega]
    by_cases f : t=x
    · exact Jetty.two (a.chain.pair (t:=t+1) (by omega) (by omega)).2.1 (by omega)
    exact Jetty.two (a.chain.pair (t:=t) (by omega) u).2.2 (by omega)
  rw [show cost (weak q x m) t 1=3 by unfold cost;split <;> omega]
  by_cases f : t=x
  · subst t
    cases q
    · exact a.left h
    exact False.elim (e rfl)
  by_cases g : t+1=x+m
  · rw [g]
    cases q
    · exact False.elim (e (by simp [weak];omega))
    exact a.right h
  exact Jetty.three (a.chain.three (t:=t+1) (by omega) (by omega)) (by omega)

theorem bonus (h : Heavy s q t (r-t)) (z : Int) :
    Row s q (t+1) (r+2) 1 (cost z t 1+1) := by
  obtain ⟨ts,p,e,u⟩ := Cove.cut (n:=4) (m:=cost z t 1+1) h (by unfold cost;split <;> omega)
  exact ⟨_,p,e,fun _ v => Jetty.point (u _ v) (by omega)⟩

theorem block (a : Run s q x r m) (l : x≤t) (u : t+3≤x+m) :
    Heavy s q t (r-t) ∨ Heavy s q (t+1) (r-(t+1)) ∨ Heavy s q (t+2) (r-(t+2)) := by
  have p := spread (a.tip (t:=t+1) (by omega) (by omega))
  rw [show t+1-1=t by omega,show r-(t+1)+1=r-t by omega,
    show t+1+1=t+2 by omega,show r-(t+1)-1=r-(t+2) by omega] at p
  exact p (a.tip l (by omega)) (a.tip (by omega) (by omega))

end LangtonsAnt.Basin.Weir
