import StripFourRow

/-!
# Four-column strip: projection to a single row

This argument counts all transitions, including an initial upward or
downward crossing and a final horizontal half-move.
-/

namespace LangtonsAnt.StripFour

variable {X Y : Int} {s : State} {n : Nat}

def Trace (X Y : Int) (s : State) (n : Nat) : Prop :=
  Pass (Row.read X Y s) (place X Y s) (word X Y s n) ((word X (Y+1) s n).map Bool.not)

theorem word_same (h : ¬ cross Y s.pos.2 (step s).pos.2) :
    word X Y s (n+1)=word X Y (step s) n := by
  rw [word,ite_eq_right h]

theorem word_cross (h : cross Y s.pos.2 (step s).pos.2) :
    word X Y s (n+1)=label X s.pos.1 :: word X Y (step s) n := by
  rw [word,ite_eq_left h]

theorem place_below (h : s.pos.2<Y) : place X Y s=.below := by simp [place,h]

theorem place_above (h : Y<s.pos.2) : place X Y s=.above := by
  simp [place,h,Int.not_lt.mpr (Int.le_of_lt h)]

theorem place_here (h : s.pos.2=Y) :
    place X Y s=.here (north s.dir) (label X s.pos.1) := by simp [place,h]

theorem Trace.below (h : s.pos.2<Y) (hp : Trace X Y (step s) n) : Trace X Y s (n+1) := by
  have hle : (step s).pos.2≤Y := by have := move_y s; omega
  unfold Trace at hp ⊢
  rw [place_below h,word_same (Y:=Y+1) (by unfold cross; omega)]
  rw [row_away (by omega : s.pos.2≠Y)] at hp
  by_cases he : (step s).pos.2=Y
  · have hm : (step s).dir=.north ∧ (step s).pos.1=s.pos.1 := by
      rcases move_y s with hh|hh|hh
      · exact hh.2
      · omega
      · omega
    rw [place_here he,hm.1,hm.2] at hp
    rw [word_cross (by unfold cross; omega)]
    exact Pass.enterUp hp
  rw [place_below (by omega : (step s).pos.2<Y)] at hp
  rw [word_same (by unfold cross; omega)]
  exact hp

theorem Trace.above (h : Y<s.pos.2) (hp : Trace X Y (step s) n) : Trace X Y s (n+1) := by
  have hle : Y≤(step s).pos.2 := by have := move_y s; omega
  unfold Trace at hp ⊢
  rw [place_above h,word_same (Y:=Y) (by unfold cross; omega)]
  rw [row_away (by omega : s.pos.2≠Y)] at hp
  by_cases he : (step s).pos.2=Y
  · have hm : (step s).dir=.south ∧ (step s).pos.1=s.pos.1 := by
      rcases move_y s with hh|hh|hh
      · omega
      · exact hh.2
      · omega
    rw [place_here he,hm.1,hm.2] at hp
    rw [word_cross (by unfold cross; omega),List.map_cons]
    exact Pass.enterDown hp
  rw [place_above (by omega : Y<(step s).pos.2)] at hp
  rw [word_same (by unfold cross; omega)]
  exact hp

theorem Trace.here (hb : Band X s (n+2)) (hv : s.dir.horizontal=false)
    (hy : s.pos.2=Y) (ha : axisParity s=(X+Y)%2)
    (hp : Trace X Y (step (step s)) n) : Trace X Y s (n+2) := by
  have hh := moves_horizontally hv
  obtain ⟨hl,hrow,hx,he⟩ := row_move hb.start hb.tail.start hy hv ha
  unfold Trace at hp ⊢
  rw [hrow] at hp
  rw [place_here hy,
    word_same (Y:=Y) (s:=s) (by unfold cross; omega),
    word_same (Y:=Y+1) (s:=s) (by unfold cross; omega)]
  cases ho : (Row.read X Y s).out (north s.dir) (label X s.pos.1) with
  | false =>
    rw [ho] at he
    simp only [Bool.false_eq_true,↓reduceIte] at he
    rw [place_below (by omega : (step (step s)).pos.2<Y)] at hp
    rw [word_cross (Y:=Y) (by unfold cross; omega),hx,
      word_same (Y:=Y+1) (by unfold cross; omega)]
    exact Pass.exitDown hl ho hp
  | true =>
    rw [ho] at he
    simp only [↓reduceIte] at he
    rw [place_above (by omega : Y<(step (step s)).pos.2)] at hp
    rw [word_same (Y:=Y) (by unfold cross; omega),
      word_cross (Y:=Y+1) (by unfold cross; omega),hx,List.map_cons]
    exact Pass.exitUp hl ho hp

theorem heading_step (s : State) : (step s).dir.horizontal=(!s.dir.horizontal) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,hd,hc,turn,Direction.horizontal,Direction.left,Direction.right]

theorem passage (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hv : s.pos.2=Y → s.dir.horizontal=false) : Trace X Y s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact Pass.stop _ _
    | succ n =>
      by_cases hy : s.pos.2=Y
      · have hd := hv hy
        have hh := moves_horizontally hd
        cases n with
        | zero =>
          unfold Trace
          rw [word_same (Y:=Y) (by unfold cross; omega),
            word_same (Y:=Y+1) (by unfold cross; omega)]
          exact Pass.stop _ _
        | succ n =>
          apply Trace.here hb hd hy ha
          apply ih n (by omega) hb.tail.tail ((axisParity_run s 2).trans ha)
          intro _
          rw [heading_step,heading_step,Bool.not_not,hd]
      have htrace : Trace X Y (step s) n := by
        apply ih n (by omega) hb.tail ((axisParity_run s 1).trans ha)
        intro h
        rcases move_y s with hm|hm|hm
        · rw [hm.2.1]; rfl
        · rw [hm.2.1]; rfl
        · omega
      by_cases h : s.pos.2<Y
      · exact htrace.below h
      · exact htrace.above (by omega)

end LangtonsAnt.StripFour
