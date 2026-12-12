import NotchStrip

/-!
# Rigidly normalize a reverse blank contact

The frame which makes the reverse comparison start at the origin
facing north makes the forward blank comparison exactly `back blank`.
This keeps both remote witnesses in the same coordinate system.
-/
namespace LangtonsAnt.LowBlack.Notch
open VirginCorner TimeReversal

def localPoint (d : Direction) (p z : Point) :=
  rotatePoint (inverseRotation d) (subPoint z p)

def localState (d : Direction) (p : Point) (s : State) : State :=
  ⟨fun z => s.board (place d p z),localPoint d p s.pos,rotateDir (inverseRotation d) s.dir⟩

theorem place_localPoint (d : Direction) (p z : Point) :
    place d p (localPoint d p z) = z := by simp [place,localPoint]

theorem localPoint_place (d : Direction) (p z : Point) :
    localPoint d p (place d p z) = z := by simp [place,localPoint]

theorem localState_run (d : Direction) (p : Point) (s : State) (n : Nat) :
    run (localState d p s) n = localState d p (run s n) := by
  have hp : pose d p (localState d p s) = s := by
    simp [pose,translate,rotateState,localState,place,localPoint]
  have hl (v : State) : localState d p (pose d p v) = v := by
    simp [pose,translate,rotateState,localState,place,localPoint]
  have h := congrArg (localState d p) (pose_run d p (localState d p s) n)
  rw [hp,hl] at h
  exact h.symm

theorem local_black (d : Direction) (p : Point) (s : State) (z : Point) :
    (localState d p s).board (localPoint d p z) = s.board z := by
  simp only [localState,place_localPoint]

theorem local_finite (d : Direction) (p : Point) {s : State} (h : FiniteSupport s.board) :
    FiniteSupport (localState d p s).board := by
  obtain ⟨xs,hx⟩ := h
  exact ⟨xs.map (localPoint d p),fun z hz =>
    List.mem_map.mpr ⟨_,hx (place d p z) hz,localPoint_place d p z⟩⟩

theorem local_few (d : Direction) (p : Point) {s : State} {k : Nat} (h : Few s k) :
    Few (localState d p s) k := by
  obtain ⟨xs,hl,hx⟩ := h
  exact ⟨xs.map (localPoint d p),by rw [List.length_map];exact hl,fun z hz =>
    List.mem_map.mpr ⟨_,hx (place d p z) hz,localPoint_place d p z⟩⟩

theorem local_reverse (p : Point) (d : Direction) :
    localState (oppositeC d) (move p (oppositeC d)) (back (whiteAt p d)) = blank := by
  cases d <;> simp [back,whiteAt,localState,localPoint,blank,subPoint,oppositeC,rotatePoint,
    inverseRotation,rotateDir,Direction.left,Direction.right]

theorem local_forward (p : Point) (d : Direction) :
    localState (oppositeC d) (move p (oppositeC d)) (whiteAt p d) = back blank := by
  cases d <;> simp [back,whiteAt,localState,localPoint,blank,subPoint,oppositeC,rotatePoint,
    inverseRotation,rotateDir,Direction.left,Direction.right,move] <;> omega

theorem local_contact {u v : State} {d : Direction} {p : Point} {i : Nat}
    (he : localState d p u = blank) (hp : v.pos = u.pos) (hd : v.dir = u.dir)
    (hc : FirstContact v.board u i) : BlackContact blank (localState d p v) i := by
  have hh (j : Nat) : (localState d p v).board (run blank j).pos = v.board (run u j).pos := by
    rw [← he,localState_run]
    exact local_black _ _ _ _
  refine ⟨?_,?_,?_,?_,(hh i).trans hc.1⟩
  · rw [← he]
    simp only [localState,hp]
  · rw [← he]
    simp only [localState,hd]
  · intro j hj
    rw [hh,hc.2 j hj]
    rfl
  · rw [hh,hc.1]
    exact (by decide : true ≠ false)

theorem blank_distant (R : Nat) :
    ∃ J, 12080 ≤ J ∧ ∀ i ≥ J, ∀ j ≥ J,
      ((run blank i).pos.1 ≤ -(R : Int)-300 ∧ (run blank i).pos.2 ≤ -(R : Int)-300) ∧
      ((R : Int)+3 ≤ (run (back blank) j).pos.1 ∧ (R : Int)+3 ≤ (run (back blank) j).pos.2) := by
  have ha : Advances blank (-2,-2) := advances blank_highway ⟨.inr rfl,.inr rfl⟩
  have hb : Advances (back blank) (2,2) := by
    rw [show back blank = whiteAt (0,-1) .south by rfl,
      show ((2,2) : Point) = rotatePoint .south (-2,-2) by rfl]
    exact advances (whiteAt_standard (0,-1) .south).1 ⟨.inl rfl,.inl rfl⟩
  obtain ⟨T,hT⟩ := ha (R+300)
  obtain ⟨U,hU⟩ := hb (R+3)
  refine ⟨12080+T+U,by omega,fun i hi j hj => ?_⟩
  have hx := hT i (by omega)
  have hy := hU j (by omega)
  simp [along] at hx hy
  omega

end LangtonsAnt.LowBlack.Notch

