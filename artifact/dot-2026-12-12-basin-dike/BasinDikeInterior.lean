import BasinLeveeReport

/-!
# The signed junction term across an interior row

Each low is indexed by column t, its peak by t+1 and the
junction directly above the low by t. Concatenation uses
disjoint column intervals on the peak rank. The two end
values are kept explicitly, including the empty interval.
-/
namespace LangtonsAnt.Basin.Dike
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Levee

noncomputable def V (s : State) (q : Bool) (r t : Int) := value s q t (r-t)

variable {s : State} {q : Bool} {x r t : Int} {m n k : Nat}

theorem unit (p : Credit k (Touch s q (t+1) (r-t+1))) :
    Row s q (t+1) (r+2) 1 k := by
  obtain ⟨ts,u,v,w⟩ := p
  exact ⟨_,u,v,fun _ e => Jetty.point (w _ e) (by omega)⟩

theorem one (a : Run s q x r m) (l : x<t) (u : t+1<x+m) :
    ∃ k : Nat, Row s q (t+1) (r+2) 1 k ∧
      11 + V s q r (t+1) - V s q r t ≤ 3*(k:Int) := by
  have d := a.tip (t:=t) (by omega) (by omega)
  have left : At s q (t-1) (r-t+1) := by
    rw [show r-t+1=r-(t-1) by omega]
    exact a.active _ (by omega) (by omega)
  have right : At s q (t+1) (r-t-1) := by
    rw [show r-t-1=r-(t+1) by omega]
    exact a.active _ (by omega) u
  obtain ⟨k,_,_,p,v⟩ := local_charge d left right
  refine ⟨k,unit p,?_⟩
  rw [show r-t-1=r-(t+1) by omega] at v
  exact v

theorem interior (a : Run s q x r m) (l : x<t) (u : t+n<x+m) :
    ∃ k : Nat, Row s q (t+1) (r+2) n k ∧
      11*(n:Int) + V s q r (t+n) - V s q r t ≤ 3*(k:Int) := by
  induction n with
  | zero =>
    exact ⟨0,⟨[],by simp,rfl,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨k,p,v⟩ := ih (by omega)
    obtain ⟨j,e,w⟩ := one a (t:=t+n) (by omega) (by omega)
    rw [show t+n+1=t+1+n by omega] at e
    refine ⟨k+j,Row.concat p e,?_⟩
    rw [show t+↑(n+1)=t+n+1 by omega]
    omega

end LangtonsAnt.Basin.Dike
