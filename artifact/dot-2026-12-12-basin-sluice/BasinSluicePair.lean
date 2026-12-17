import BasinSluiceStop

/-!
# What a budget of two free odd times entails

The first component before the first wall hit is a singleton.
The second starts by the peak immediately before the first low
at the latest. No participating query after its start may skip
its predecessor two steps earlier.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

structure Pair (s : State) (q : Bool) (x r : Int) (m d u k : Nat) : Prop where
  event : First s q x r m (k+2)
  early : Earliest s q x r m d
  later : EvenLayer s q x r m u
  last : EvenLayer s q x r m k
  less : d+2<u
  bound : u≤k
  gap : ¬EvenLayer s q x r m (u-2)
  find : ∀ {i}, d<i → EvenLayer s q x r m i → u≤i
  clean : ¬Credit 3 (Bonus s q x r m)

theorem pair (a : First s q x r m (k+2)) (h : ¬Credit 3 (Bonus s q x r m)) :
    ∃ d u, Pair s q x r m d u k := by
  obtain ⟨i,l,b,p,_⟩ := a.lift
  obtain ⟨d,v,e⟩ := exists_first_nat (EvenLayer s q x r m) ⟨i,b⟩
  have y : Earliest s q x r m d :=
    ⟨v,fun j z => Nat.le_of_not_gt fun n => e _ n z⟩
  have b0 := y.2 i b
  let next := fun j => d<j ∧ EvenLayer s q x r m j
  obtain ⟨u,⟨g,w⟩,f⟩ := exists_first_nat next ⟨k,by omega,p⟩
  have ub : u≤k := Nat.le_of_not_gt (fun n => f k n ⟨by omega,p⟩)
  have skip : d+2<u := by
    have d1 : d+1≠u := by
      intro j
      have e1 := (a.before v (by omega)).2.2
      have e2 := (a.before w (by omega)).2.2
      have := rank_step s q d
      rw [←j] at e2
      omega
    have d2 : d+2≠u := by
      intro j
      exact first_stop a y (by omega) (j.symm ▸ w)
    omega
  exact ⟨d,u,a,y,w,p,skip,ub,fun z => f _ (by omega) ⟨by omega,z⟩,
    fun {_} e p => Nat.le_of_not_gt fun j => f _ j ⟨e,p⟩,h⟩

theorem Pair.none (a : Pair s q x r m d u k)
    (g : Bonus s q x r m i) (n : i≠d-1) (t : i≠u-1) : False :=
  a.clean (triple (earliest_bonus a.event.link a.early)
    (start a.event.link a.later a.gap) g (by have := a.less;omega) (Ne.symm n) (Ne.symm t))

theorem Pair.latch (a : Pair s q x r m d u k) (l : u<i) (z : EvenLayer s q x r m i) :
    EvenLayer s q x r m (i-2) := by
  apply Classical.byContradiction
  intro g
  have := a.less
  exact a.none (start a.event.link z g) (by omega) (by omega)

end LangtonsAnt.Basin.Sluice
