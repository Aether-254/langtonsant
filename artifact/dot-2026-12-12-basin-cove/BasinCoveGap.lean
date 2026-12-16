import BasinCoveLaunch

/-!
# Two disjoint predecessor credits

The high row cannot return to the same site by an unbroken
two-step descent. A gap gives a second predecessor that does
not coincide with any credited successor, even if the credit
list did not happen to select the visits defining the gap.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy

def Split (P : Nat → Prop) : Prop :=
  ∃ i j, P i ∧ P j ∧ i<j ∧ 1<j ∧ ¬P (j-2)

variable {s : State} {q : Bool} {x r : Int} {m t n : Nat} {P Q : Nat → Prop}

theorem First.gap (a : First s q x r m t) : Split (EvenLayer s q x r m) := by
  obtain ⟨i,j,hi,hj,u,v,e⟩ := a.twins
  apply Classical.byContradiction
  intro hn
  have falling (k : Nat) (lt : i<k) (le : k≤j) (p : EvenLayer s q x r m k) :
      sign q (run s k).pos.1 < sign q (run s i).pos.1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have long : i+2≤k := by
        by_cases hh : k=i+1
        · subst k
          have := a.before u (by omega)
          have := a.before p (by omega)
          have := rank_step s q i
          omega
        omega
      have prev : EvenLayer s q x r m (k-2) :=
        Classical.byContradiction fun hh => hn ⟨i,k,u,p,lt,by omega,hh⟩
      have d := a.step (i:=k-2) (by omega) prev (by rw [show k-2+2=k by omega];exact p)
      rw [show k-2+2=k by omega] at d
      by_cases he : k-2=i
      · rwa [he] at d
      exact Int.lt_trans d (ih (k-2) (by omega) (by omega) (by omega) prev)
  have := falling j hi (by omega) v
  rw [e] at this
  exact Int.lt_irrefl _ this

theorem both (shown : Credit n P) (split : Split P)
    (hs : ∀ i, P i → 0<i)
    (hp : ∀ i, P i → Q (i-1)) (hq : ∀ i, P i → Q (i+1)) :
    Credit (n+2) Q := by
  obtain ⟨i,j,pi,pj,lt,hj,hn⟩ := split
  obtain ⟨k,pk,hm⟩ := exists_first_nat P ⟨i,pi⟩
  have hk : k≤i := Nat.le_of_not_gt fun hh => hm _ hh pi
  have h0 := hs k pk
  obtain ⟨ts,ht,hl,hu⟩ := shown
  have ne : k-1≠j-1 := by omega
  have early : k-1∉ts.map Nat.succ := by
    intro e
    obtain ⟨a,ha,v⟩ := List.mem_map.mp e
    exact hm _ (by omega : a<k) (hu _ ha)
  have late : j-1∉ts.map Nat.succ := by
    intro e
    obtain ⟨a,ha,v⟩ := List.mem_map.mp e
    apply hn
    rw [show j-2=a by omega]
    exact hu _ ha
  refine ⟨(k-1)::(j-1)::ts.map Nat.succ,?_,by simp [hl],?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [ne,early],
      List.nodup_cons.mpr ⟨late,List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) ht⟩⟩
  intro a ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl|rfl|b
  · exact hp _ pk
  · exact hp _ pj
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp b
  exact hq _ (hu _ hv)

end LangtonsAnt.Basin.Cove
