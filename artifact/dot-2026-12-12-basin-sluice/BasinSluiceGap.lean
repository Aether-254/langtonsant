import BasinSluiceBridge

/-!
# A second start at the repeated peak would leave another free hub

The two approach hubs are the same point, not merely the same
translation class. An interposed visit cannot immediately follow
a participating query: the only candidate would use the other
side of the earliest peak.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem open_white (a : First s q x r m t) (e : EvenLayer s q x r m i)
    (g : ¬EvenLayer s q x r m (i-2)) (v : Cell s q x r m (i-1)) :
    readColor s (i-1)=false := by
  have h := legs a v
  have := length a.link e
  rw [show i-1+1=i by omega,show i-1-1=i-2 by omega] at h
  cases z : readColor s (i-1)
  · rfl
  rw [z] at h
  exact False.elim (g (h.mpr e))

theorem location (h : rank s q i=rank s q j)
    (v : (run s i).pos.1=(run s j).pos.1) : (run s i).pos=(run s j).pos := by
  refine Prod.ext v ?_
  unfold rank height at h
  cases q <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

theorem Pair.no_gap (a : Pair s q x r m d u k) (h : 2≤m) : u<k := by
  have v := a.bound
  have b := a.less
  apply Nat.lt_of_le_of_ne v
  intro e
  subst u
  have hit := a.internal h
  have l := incoming a.event a.early.1 (by omega)
  have r' := incoming a.event a.last (by omega)
  have g := congrArg Prod.fst a.repeat
  have eq : (run s (d-1)).pos=(run s (k-1)).pos :=
    location (l.1.trans r'.1.symm) (by omega)
  have t := length a.event.link a.early.1
  have i : ¬EvenLayer s q x r m (d-2) := fun q => by have := a.early.2 _ q;omega
  have z := open_white a.event a.early.1 i (same hit eq)
  have f := open_white a.event a.last a.gap hit
  obtain ⟨j,p,w,g',_⟩ := between z f eq (by omega)
  have r0 := same hit (g'.trans eq)
  have g0 : Bonus s q x r m j := by
    refine ⟨?_,?_,?_⟩
    · unfold OddLayer;unfold Cell at r0;omega
    · unfold Fence;unfold Cell at r0;omega
    intro n vn hn
    have t0 := a.early.2 n vn
    have nd : n=d := by
      by_cases q : d<n
      · have := a.find q vn;omega
      omega
    have o := (outgoing a.event a.early.1 (by omega)).2
    have a0 := congrArg Prod.fst g'
    rw [show j=d+1 by omega] at a0
    have d0 := l.2
    unfold lead at d0 o
    cases q <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at d0 o <;> omega
  exact a.none g0 (by omega) (by omega)

end LangtonsAnt.Basin.Sluice
