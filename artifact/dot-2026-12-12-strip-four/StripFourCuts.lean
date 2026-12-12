import StripFourTrace

/-!
# A horizontal cut in a four-column strip is crossed at most 21 times

The two orientations differ by reflection. Every upper return word is
accepted by the certificate: projecting a row introduces the word one
row higher, which starts strictly later. After the first crossing, the
remaining word is simultaneously a lower return word.
-/

namespace LangtonsAnt.StripFour
open Return
open StripRow (view view_axis view_step view_run point signed)

variable {X Y : Int} {s : State} {n : Nat}

theorem Band.flipX (h : Band X s n) : Band (-X-3) (view false false s) n := by
  intro i hi
  rw [view_run]
  have := h i hi
  simp only [view,point,signed,Bool.false_eq_true,↓reduceIte]
  omega

theorem Band.flipY (h : Band X s n) : Band X (view true true s) n := by
  intro i hi
  rw [view_run]
  exact h i hi

theorem word_flipX (s : State) (X Y : Int) (n : Nat) :
    word (-X-3) Y (view false false s) n = (word X Y s n).map Bool.not := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have he : label (-X-3) (view false false s).pos.1=(!label X s.pos.1) := by
      change decide (-X-3+2≤ -s.pos.1)=(!decide (X+2≤s.pos.1))
      by_cases h : X+2≤s.pos.1
      · rw [decide_eq_true h,decide_eq_false (by omega)]
        rfl
      · rw [decide_eq_false h,decide_eq_true (by omega)]
        rfl
    rw [word,word,view_step,ih,he]
    change (if cross Y s.pos.2 (step s).pos.2 then _ else _) = _
    split <;> rfl

theorem word_flipY (s : State) (X Y : Int) (n : Nat) :
    word X (1-Y) (view true true s) n = word X Y s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have he : cross (1-Y) (view true true s).pos.2 (view true true (step s)).pos.2 ↔
        cross Y s.pos.2 (step s).pos.2 := by
      change cross (1-Y) (-s.pos.2) (-(step s).pos.2) ↔ _
      unfold cross
      omega
    rw [word,word,view_step,ih]
    simp only [he]
    rfl

theorem accepted (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2<Y) :
    root.accept (word X Y s n) = true := by
  induction n generalizing X Y s with
  | zero => rfl
  | succ n ih =>
    have hp := passage hb ha (by intro h; omega)
    unfold Trace at hp
    rw [place_below hy] at hp
    apply hp.sound
    have hn : (step s).pos.2 < Y+1 := by have := move_y s; omega
    rw [word_same (by unfold cross; omega),←word_flipX]
    apply ih hb.tail.flipX
    · rw [view_axis,axisParity_step,ha]
      omega
    · exact hn

theorem accepted_from_above (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : Y≤s.pos.2) :
    root.accept ((word X Y s n).map Bool.not) = true := by
  rw [←word_flipY,←word_flipX]
  apply accepted hb.flipY.flipX
  · rw [view_axis,view_axis,ha]
    omega
  · change -s.pos.2 < 1-Y
    omega

theorem tail_accepted {x : Bool} {l : List Bool}
    (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2<Y)
    (he : word X Y s n = x::l) : root.accept (l.map Bool.not) = true := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    by_cases hn : (step s).pos.2<Y
    · rw [word_same (by unfold cross; omega)] at he
      exact ih hb.tail ((axisParity_step s).trans ha) hn he
    rw [word_cross (by unfold cross; omega),List.cons.injEq] at he
    rw [←he.2]
    exact accepted_from_above hb.tail ((axisParity_step s).trans ha) (by omega)

theorem aligned_limit (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2<Y) :
    (word X Y s n).length ≤ 21 := by
  have hw := accepted hb ha hy
  cases he : word X Y s n with
  | nil => simp
  | cons x l =>
    rw [he] at hw
    exact joint_limit hw (tail_accepted hb ha hy he)

theorem below_limit (hb : Band X s n) (hy : s.pos.2<Y) : (word X Y s n).length ≤ 21 := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact aligned_limit hb ha hy
  have h : axisParity (view false false s)=(-X-3+Y)%2 := by
    rw [view_axis]
    unfold axisParity at *
    omega
  have he := aligned_limit hb.flipX h hy
  rw [word_flipX,List.length_map] at he
  exact he

/-- Count upward and downward crossings together, with no initial
heading, board, or choice of cut restriction. -/
theorem crossings (hb : Band X s n) (Y : Int) : (word X Y s n).length ≤ 21 := by
  by_cases hy : s.pos.2<Y
  · exact below_limit hb hy
  rw [←word_flipY]
  apply below_limit hb.flipY
  change -s.pos.2 < 1-Y
  omega

end LangtonsAnt.StripFour
