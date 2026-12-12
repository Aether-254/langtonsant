import StripFourPath

/-!
# Timing the projected path

Keep the same projection as for the crossing bound, additionally
recording how many moves start on this row. In particular a terminal
horizontal half-move must be legal in the four-column strip.
-/

namespace LangtonsAnt.StripFour.Tariff

variable {X Y : Int} {s : State} {n : Nat}

def time (Y : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => time Y (step s) n + if s.pos.2=Y then 1 else 0

def Project (X Y : Int) (s : State) (n : Nat) : Prop :=
  Path (Row.read X Y s) (place X Y s) (word X Y s n)
    ((word X (Y+1) s n).map Bool.not) (time Y s n)

theorem Project.below (h : s.pos.2<Y) (hp : Project X Y (step s) n) : Project X Y s (n+1) := by
  have hle : (step s).pos.2≤Y := by have := move_y s; omega
  unfold Project at hp ⊢
  rw [time,ite_eq_right (by omega : s.pos.2≠Y),Nat.add_zero]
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
    exact Path.enterUp hp
  rw [place_below (by omega : (step s).pos.2<Y)] at hp
  rw [word_same (by unfold cross; omega)]
  exact hp

theorem Project.above (h : Y<s.pos.2) (hp : Project X Y (step s) n) : Project X Y s (n+1) := by
  have hle : Y≤(step s).pos.2 := by have := move_y s; omega
  unfold Project at hp ⊢
  rw [time,ite_eq_right (by omega : s.pos.2≠Y),Nat.add_zero]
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
    exact Path.enterDown hp
  rw [place_above (by omega : Y<(step s).pos.2)] at hp
  rw [word_same (by unfold cross; omega)]
  exact hp

theorem Project.here (hb : Band X s (n+2)) (hv : s.dir.horizontal=false)
    (hy : s.pos.2=Y) (ha : axisParity s=(X+Y)%2)
    (hp : Project X Y (step (step s)) n) : Project X Y s (n+2) := by
  have hh := moves_horizontally hv
  obtain ⟨hl,hrow,hx,he⟩ := row_move hb.start hb.tail.start hy hv ha
  unfold Project at hp ⊢
  rw [hrow] at hp
  rw [time,time,ite_eq_left hy,ite_eq_left (hh.trans hy)]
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
    exact Path.exitDown hl ho hp
  | true =>
    rw [ho] at he
    simp only [↓reduceIte] at he
    rw [place_above (by omega : Y<(step (step s)).pos.2)] at hp
    rw [word_same (Y:=Y) (by unfold cross; omega),
      word_cross (Y:=Y+1) (by unfold cross; omega),hx,List.map_cons]
    exact Path.exitUp hl ho hp

theorem project (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hv : s.pos.2=Y → s.dir.horizontal=false) : Project X Y s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact Path.stop _ _
    | succ n =>
      by_cases hy : s.pos.2=Y
      · have hd := hv hy
        have hh := moves_horizontally hd
        cases n with
        | zero =>
          unfold Project
          rw [word_same (Y:=Y) (by unfold cross; omega),
            word_same (Y:=Y+1) (by unfold cross; omega)]
          rw [time,ite_eq_left hy,place_here hy]
          exact Path.half (row_move hb.start hb.tail.start hy hd ha).1
        | succ n =>
          apply Project.here hb hd hy ha
          apply ih n (by omega) hb.tail.tail ((axisParity_run s 2).trans ha)
          intro _
          rw [heading_step,heading_step,Bool.not_not,hd]
      have htrace : Project X Y (step s) n := by
        apply ih n (by omega) hb.tail ((axisParity_run s 1).trans ha)
        intro h
        rcases move_y s with hm|hm|hm
        · rw [hm.2.1]; rfl
        · rw [hm.2.1]; rfl
        · omega
      by_cases h : s.pos.2<Y
      · exact htrace.below h
      · exact htrace.above (by omega)

theorem center_test (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2=Y)
    (hl : (rate.walk ((word X Y s n).map Bool.not)).live=true)
    (hu : (rate.walk ((word X (Y+1) s n).map Bool.not)).live=true) :
    test true (rate.walk ((word X Y s n).map Bool.not))
      (rate.walk ((word X (Y+1) s n).map Bool.not)) (time Y s n)=true := by
  by_cases hv : s.dir.horizontal=false
  · have hp := project hb ha (fun _ => hv)
    unfold Project at hp
    rw [place_here hy] at hp
    exact hp.center hl hu
  cases n with
  | zero => exact (Path.stop (Row.read X Y s) (.here true false)).center hl hu
  | succ n =>
    have hm : (step s).pos.2=Y+1 ∨ (step s).pos.2=Y-1 := by
      cases hs : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hs,hc,Direction.horizontal,turn,Direction.left,Direction.right,move,hy] at hv ⊢
    have hp := project hb.tail ((axisParity_step s).trans ha) (by intro he; omega)
    unfold Project at hp
    rw [time,ite_eq_left hy]
    rcases hm with ht|ht
    · rw [place_above (by omega : Y<(step s).pos.2)] at hp
      rw [word_same (Y:=Y) (by unfold cross; omega)] at hl ⊢
      rw [word_cross (Y:=Y+1) (by unfold cross; omega),List.map_cons] at hu ⊢
      exact hp.goHigh hl hu
    · rw [place_below (by omega : (step s).pos.2<Y)] at hp
      rw [word_cross (Y:=Y) (by unfold cross; omega)] at hl ⊢
      rw [word_same (Y:=Y+1) (by unfold cross; omega)] at hu ⊢
      exact hp.goLow hl hu

end LangtonsAnt.StripFour.Tariff
