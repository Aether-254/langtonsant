import BasinSluiceSquare

/-!
# Another low forces continuation past the square

A second occupied column has a later wall hit. If there are
only two free odd queries, the even component therefore contains
the transfer peak as well as the next even query. In particular
the transfer is not being assumed to stay inside the interval.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem Pair.reach (a : Pair s q x r m d u k) (b : u≤i)
    (p : ¬EvenLayer s q x r m (i+1)) (l : i≤j) (t : EvenLayer s q x r m j) :
    EvenLayer s q x r m i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases j0 : j=i
    · rwa [←j0]
    have j1 : j≠i+1 := fun f => p (f ▸ t)
    exact ih (j-2) (by omega) (by omega) (a.latch (by omega) t)

theorem another (a : First s q x r m (k+2)) (h : 2≤m) (p : EvenLayer s q x r m k) :
    ∃ j, k+8≤j ∧ EvenLayer s q x r m j := by
  obtain ⟨z,l,v,e⟩ : ∃ z : Int, x≤z ∧ z<x+m ∧ z≠(run s (k+2)).pos.1 := by
    by_cases f : (run s (k+2)).pos.1=x
    · exact ⟨x+1,by omega,by omega,by omega⟩
    exact ⟨x,by omega,by omega,by omega⟩
  obtain ⟨j,t⟩ := a.link.chain.low z l v
  have b : Low s q x r m j := by
    unfold Low rank height
    simp only [t,sign_twice]
    omega
  have n := a.least _ b
  have g : j≠k+2 := by
    intro eq
    subst j
    have f := congrArg Prod.fst t
    exact e f.symm
  refine ⟨j,?_,.inl b⟩
  obtain ⟨_,_,a3,a4,a5,a6⟩ := loop a p
  have a7 := rank_step s q (k+6)
  rw [show k+6+1=k+7 from rfl] at a7
  have y := b.2.2
  by_cases f : k+8≤j
  · exact f
  rcases show j=k+3 ∨ j=k+4 ∨ j=k+5 ∨ j=k+6 ∨ j=k+7 by omega with
    rfl|rfl|rfl|rfl|rfl <;> omega

theorem Pair.bridge (a : Pair s q x r m d u k) (h : 2≤m) :
    EvenLayer s q x r m (k+6) ∧ EvenLayer s q x r m (k+8) := by
  obtain ⟨j,l,p⟩ := another a.event h a.last
  have b := a.bound
  have t := (square a.event a.last).1
  have f := rank_step s q (k+6)
  have g := rank_step s q (k+7)
  have z := rank_step s q (k+8)
  rw [show k+6+1=k+7 from rfl] at f
  rw [show k+7+1=k+8 from rfl] at g
  rw [show k+8+1=k+9 from rfl] at z
  have odd : ¬EvenLayer s q x r m (k+9) := by unfold EvenLayer; omega
  have v := a.reach (by omega : u≤k+8) odd l p
  have w := a.latch (by omega) v
  rw [show k+8-2=k+6 by omega] at w
  exact ⟨w,v⟩

theorem Pair.internal (a : Pair s q x r m d u k) (h : 2≤m) :
    Cell s q x r m (k-1) := by
  have p := (a.bridge h).1
  have t := (square a.event a.last).2.1
  have z := (square a.event a.last).1
  have g := incoming a.event a.last (by omega)
  have e := a.event.before a.last (by omega)
  unfold Cell
  unfold EvenLayer at p
  unfold lead at t g
  cases q <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at t g <;> omega

end LangtonsAnt.Basin.Sluice
