import BasinCoveStretch

/-!
# An unused time at either occupied boundary

A west exterior low contact forces a white north-west turn at
the first junction. The two neighbors of that white event have
columns x and x−1, neither in the appropriate even interval.
Similarly an east exterior contact gives the south-right turn
at the last junction. Only the white event itself is charged,
inside the same fence. The two adjacent times are never charged
to this block, so this argument does not enlarge its halo.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def Spare (s : State) (q : Bool) (x r : Int) (m i : Nat) : Prop :=
  OddLayer s q x r m i ∧ Fence s q x (x+m) r i ∧
  ¬EvenLayer s q x r m (i-1) ∧ ¬EvenLayer s q x r m (i+1)

variable {s : State} {q : Bool} {x r t : Int} {m i : Nat}

theorem spare (v : Touch s q t (r-t+1) i) (l : x≤t) (u : t≤x+m)
    (h : ¬EvenLayer s q x r m (arm q i)) (g : ¬EvenLayer s q x r m (leg q i)) :
    Spare s q x r m i := by
  have y : (run s i).pos.1=t ∧ rank s q i=r+1 := by
    have p := Jetty.point (r:=r+1) v (by omega)
    exact ⟨by omega,p.2.2⟩
  refine ⟨by unfold OddLayer;omega,by unfold Fence;omega,?_⟩
  cases q <;> simp only [arm,leg,Bool.false_eq_true,ite_false,ite_true] at h g
  · exact ⟨h,g⟩
  exact ⟨g,h⟩

theorem west (a : Run s q x r m) (w : At s q (x-1) (r-(x-1))) :
    ∃ i, Spare s q x r m i := by
  rw [show r-(x-1)=r-x+1 by omega] at w
  obtain ⟨p,i,h,k⟩ := (a.expose (t:=x) (by omega) (by omega)).west w
  rcases p.white h with ⟨_,v⟩|⟨v,_⟩
  · exact False.elim (k.no_right v)
  refine ⟨i,spare h.here (by omega) (by omega) ?_ ?_⟩
  · unfold North Touch at v
    unfold EvenLayer rank height
    simp only [v,sign_twice]
    omega
  unfold West Touch at k
  unfold EvenLayer rank height
  simp only [k,sign_twice]
  omega

theorem east (a : Run s q x r m) (w : At s q (x+m) (r-(x+m))) :
    ∃ i, Spare s q x r m i := by
  obtain ⟨p,i,h,k⟩ := (a.expose (t:=x+m) (by omega) (by omega)).south w
  rcases p.white h with ⟨_,v⟩|⟨v,_⟩
  · refine ⟨i,spare h.here (by omega) (by omega) ?_ ?_⟩
    · unfold South Touch at k
      unfold EvenLayer rank height
      simp only [k,sign_twice]
      omega
    unfold Right Touch at v
    unfold EvenLayer rank height
    simp only [v,sign_twice]
    omega
  exact False.elim (k.no_north v)

end LangtonsAnt.Basin.Cove
