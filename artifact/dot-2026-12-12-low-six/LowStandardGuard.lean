import LowGuard

/-!
# The late black-corner obstruction depends only on the turn word

The pose at the beginning of a standard tail fixes a rigid copy of
the blank reference trajectory. Thus the same local guard applies to
*any* eventually standard state, without a specified initial board.
-/
namespace LangtonsAnt.LowBlack

def Guard (u : State) (T : Nat) : Prop :=
  ∀ i ≥ T, ∀ q, (∀ j ≤ i, Box (run u i).pos q (run u j).pos) →
    ¬ Box (run u i).pos q (blackNext (run u i))

private theorem reference_guard {i : Nat} (hi : 12184 ≤ i) {q : Point}
    (hb : ∀ j, 12080 ≤ j → j ≤ i → Box (run blank i).pos q (run blank j).pos) :
    ¬ Box (run blank i).pos q (blackNext (run blank i)) := by
  have hp := (blank_highway (i-104) (by omega)).1
  rw [show i-104+104 = i by omega] at hp
  have hx := hb (i-104) (by omega) (by omega)
  have hn : ∀ z, Box (run blank i).pos q z → NorthEast (run blank i).pos z := by
    intro z hz
    simp only [Box,AxisBox,NorthEast] at hx hz ⊢
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp only at h₁ h₂
    omega
  exact fun h => guard_tail hi (fun j hj he => hn _ (hb j hj he)) (hn _ h)

/-- The reference chart also works when the entry phase of the pose
is established by a turn word alone. -/
theorem standard_chart {u : State} {T : Nat}
    (h : ∀ n, readColor u (T+n) = standardColor n) :
    ∃ d p, ∀ n, (run u (T+n)).pos = place d p (run blank (12080+n)).pos ∧
      (run u (T+n)).dir = rotateDir d (run blank (12080+n)).dir := by
  let d := (run u T).dir
  let p := subPoint (run u T).pos (rotatePoint d (run blank 12080).pos)
  refine ⟨d,p,fun n => ?_⟩
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero]
    constructor
    · unfold place
      dsimp only [p,subPoint,addPoint]
      apply Prod.ext <;> simp only <;> omega
    · have hd : (run blank 12080).dir = .north := blank_entry.dir
      rw [hd,rotateDir_north]
  | succ n ih =>
    have hc := (h n).trans (blank_standard.2 n).symm
    have he : (run u (T+(n+1))).dir = rotateDir d (run blank (12080+(n+1))).dir := by
      rw [← Nat.add_assoc,← Nat.add_assoc]
      change turn (readColor u (T+n)) (run u (T+n)).dir =
        rotateDir d (turn (readColor blank (12080+n)) (run blank (12080+n)).dir)
      rw [hc,ih.2,rotateDir_turn]
    refine ⟨?_,he⟩
    rw [← Nat.add_assoc,← Nat.add_assoc] at he ⊢
    change move (run u (T+n)).pos (run u (T+n+1)).dir =
      place d p (move (run blank (12080+n)).pos (run blank (12080+n+1)).dir)
    rw [ih.1,he]
    simp only [place,move_addPoint,rotatePoint_move]

theorem guard_of_word {u : State} {T : Nat}
    (h : ∀ n, readColor u (T+n) = standardColor n) : Guard u (T+104) := by
  obtain ⟨d,p,hp⟩ := standard_chart h
  intro i hi q hb
  obtain ⟨t,rfl⟩ : ∃ t, i = T+t := ⟨i-T,by omega⟩
  let w := rotatePoint (inverseRotation d) (subPoint q p)
  have hw : place d p w = q := by simp [place,w]
  have hnext : blackNext (run u (T+t)) = place d p (blackNext (run blank (12080+t))) := by
    rw [blackNext,(hp t).1,(hp t).2]
    simp only [blackNext,place,move_addPoint,rotatePoint_move,rotateDir_turn]
  have hv (j : Nat) (hj : 12080 ≤ j) (hl : j ≤ 12080+t) :
      Box (run blank (12080+t)).pos w (run blank j).pos := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    apply (box_place d p _ _ _).mp
    rw [← (hp t).1,hw,← (hp a).1]
    exact hb (T+a) (by omega)
  rw [(hp t).1,← hw,hnext,box_place]
  exact reference_guard (by omega) hv

theorem standard_guard {u : State} (h : EventuallyStandard u) : ∃ T, Guard u T := by
  obtain ⟨T,_,_,ht⟩ := h
  exact ⟨T+104,guard_of_word ht.2⟩

end LangtonsAnt.LowBlack
