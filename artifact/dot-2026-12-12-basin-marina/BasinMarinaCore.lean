import BasinMarinaHigh

/-!
# Four-rank charge for an arbitrary nontrivial run

Without any upper bound on the rank-r neighbors, use the high
row of size 3m−1, then the same predecessor/successor injection
on the whole even set. All the new times obey Quay's two end
column restrictions.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x r : Int} {m : Nat}

theorem Run.large (a : Run s q x r m) (h : 2≤m) :
    Credit (8*m-1) (Fence s q x (x+m) r) := by
  have p : Credit (4*m-1) (EvenLayer s q x r m) := by
    rw [show 4*m-1=m+(3*m-1) by omega]
    apply Credit.join a.chain.first (a.high h)
    · exact fun _ e => .inl e
    · exact fun _ e => .inr ⟨e.1,by omega,e.2.2⟩
    intro i u v
    omega
  have nz (t) (e : EvenLayer s q x r m t) : 0<t := by
    apply Nat.pos_of_ne_zero
    intro ht
    subst t
    unfold EvenLayer at e
    rw [run_zero] at e
    have := a.rim.start
    omega
  have odd : Credit (4*m-1+1) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply p.neighbors (by omega) nz
    · intro t e
      apply neighbor a.chain e
      have := nz t e
      have d := (Jetty.next s q (t-1)).symm
      rwa [show t-1+1=t by omega] at d
    exact fun _ e => neighbor a.chain e (Jetty.next _ _ _)
  rw [show 8*m-1=4*m-1+(4*m-1+1) by omega]
  apply Credit.join p odd
  · intro t e;unfold EvenLayer at e;unfold Fence;omega
  · exact fun _ u => u.2
  intro t u v
  have z := v.1
  unfold EvenLayer at u
  unfold OddLayer at z
  omega

def Neighbor (s : State) (q : Bool) (x r : Int) : Prop :=
  At s q (x-1) (r-(x-1)) ∨ At s q (x+1) (r-(x+1))

theorem Run.beside (a : Run s q x r 1) (p : Neighbor s q x r) :
    Row s q x (r+1) 2 4 ∧ Twice s q (x+1) (r-x+1) := by
  have u := a.tip (t:=x) (by omega) (by omega)
  have ⟨left,right⟩ := a.chain.ends (t:=x) (by omega) (by omega)
  rcases p with w|w
  · rw [show r-(x-1)=r-x+1 by omega] at w
    obtain ⟨h,_,k⟩ := u.up.two u.low w
    exact ⟨Row.concat (Jetty.three h (by omega)) (Jetty.one right (by omega)),k⟩
  rw [show r-(x+1)=r-x-1 by omega] at w
  have e : At s q (x+1-1) (r-x-1+1) := by
    rw [show x+1-1=x by omega,show r-x-1+1=r-x by omega]
    exact u.low
  obtain ⟨h,k,_⟩ := u.east.two w e
  rw [show r-x-1+2=r-x+1 by omega] at k
  exact ⟨Row.concat (Jetty.one left (by omega)) (Jetty.three h (by omega)),k⟩

end LangtonsAnt.Basin.Marina
