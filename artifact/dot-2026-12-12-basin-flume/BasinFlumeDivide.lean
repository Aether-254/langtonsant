import BasinFlumeTwins

/-!
# The repeated peak witnesses a second component by the cutoff

An unbroken two-step chain on the earlier peaks is strictly
monotone before the first low. Hence a gap must already occur.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

theorem Start.step (a : Start s q x r m n t) (l : i+2<t)
    (e : Even s q x r m n i) (f : Even s q x r m n (i+2)) :
    sign q (run s (i+2)).pos.1 < sign q (run s i).pos.1 := by
  have hi := a.prior e (by omega)
  have hj := a.prior f l
  apply Cove.directed a.mark hi.2.2 _ hj.2.2
  have ⟨_,u,v⟩ := a.strip.after e
  rcases u.2.2 with h|h
  · have hit : Touch s q (run s (i+1)).pos.1 (r-(run s (i+1)).pos.1+1) (i+1) := by
      unfold rank height at h
      unfold Touch
      rw [show r-(run s (i+1)).pos.1+1=sign q (run s (i+1)).pos.2 by omega,sign_twice]
    unfold Quay.Fence at v
    have := a.quiet (by omega) (by omega) hit
    omega
  exact h

theorem Start.gap (a : Start s q x r m n t) : Cove.Split (Even s q x r m n) := by
  obtain ⟨i,j,hi,hj,u,v,e⟩ := a.twins
  apply Classical.byContradiction
  intro hn
  have falling (k : Nat) (lt : i<k) (le : k≤j) (p : Even s q x r m n k) :
      sign q (run s k).pos.1 < sign q (run s i).pos.1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have long : i+2≤k := by
        by_cases hh : k=i+1
        · subst k
          have := a.prior u (by omega)
          have := a.prior p (by omega)
          have := rank_step s q i
          omega
        omega
      have prev : Even s q x r m n (k-2) :=
        Classical.byContradiction fun hh => hn ⟨i,k,u,p,lt,by omega,hh⟩
      have d := a.step (i:=k-2) (by omega) prev (by rw [show k-2+2=k by omega];exact p)
      rw [show k-2+2=k by omega] at d
      by_cases he : k-2=i
      · rwa [he] at d
      exact Int.lt_trans d (ih (k-2) (by omega) (by omega) (by omega) prev)
  have := falling j hi (by omega) v
  rw [e] at this
  exact Int.lt_irrefl _ this

end LangtonsAnt.Basin.Flume
