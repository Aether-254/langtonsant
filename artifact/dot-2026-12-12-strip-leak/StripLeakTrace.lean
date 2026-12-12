import StripLeakSafe

/-!
# Five-column strip: projection to a single row

This argument counts all transitions, including an initial upward or
downward crossing and a final horizontal half-move.
-/

namespace LangtonsAnt.StripFive.Leak

open StripFour (cross north move_y moves_horizontally heading_step)

variable {X Y : Int} {s : State} {n : Nat}

def Trace (X Y : Int) (s : State) (n : Nat) : Prop :=
  Safe (phase X Y s) (Row.read X Y s) (whereAt X Y s)
    (tape X Y s n) (tape X (Y+1) s n) (tax X Y s n)

theorem tape_same (h : ¬ cross Y s.pos.2 (step s).pos.2) :
    tape X Y s (n+1)=tape X Y (step s) n := by
  rw [tape,ite_eq_right h]

theorem tape_cross (h : cross Y s.pos.2 (step s).pos.2) :
    tape X Y s (n+1)=mark X s.pos.1 :: tape X Y (step s) n := by
  rw [tape,ite_eq_left h]

theorem whereAt_below (h : s.pos.2<Y) : whereAt X Y s=.below := by simp [whereAt,h]

theorem whereAt_above (h : Y<s.pos.2) : whereAt X Y s=.above := by
  simp [whereAt,h,Int.not_lt.mpr (Int.le_of_lt h)]

theorem whereAt_here (h : s.pos.2=Y) :
    whereAt X Y s=.here (north s.dir) (mark X s.pos.1) := by simp [whereAt,h]

theorem Trace.below (h : s.pos.2<Y)
    (hp : Trace X Y (step s) n) : Trace X Y s (n+1) := by
  have hle : (step s).pos.2≤Y := by have := move_y s; omega
  unfold Trace at hp ⊢
  rw [tax_same (by omega),whereAt_below h,tape_same (Y:=Y+1) (by unfold cross; omega)]
  rw [phase_step,row_away (by omega : s.pos.2≠Y)] at hp
  by_cases he : (step s).pos.2=Y
  · have hm : (step s).dir=.north ∧ (step s).pos.1=s.pos.1 := by
      rcases move_y s with hh|hh|hh
      · exact hh.2
      · omega
      · omega
    rw [whereAt_here he,hm.1,hm.2] at hp
    rw [tape_cross (by unfold cross; omega)]
    have hc := mark_incoming X he (by rw [hm.1]; rfl)
    rw [phase_step,hm.2] at hc
    exact Safe.enterUp hc hp
  rw [whereAt_below (by omega : (step s).pos.2<Y)] at hp
  rw [tape_same (by unfold cross; omega)]
  exact hp

theorem Trace.above (h : Y<s.pos.2)
    (hp : Trace X Y (step s) n) : Trace X Y s (n+1) := by
  have hle : Y≤(step s).pos.2 := by have := move_y s; omega
  unfold Trace at hp ⊢
  rw [tax_same (by omega),whereAt_above h,tape_same (Y:=Y) (by unfold cross; omega)]
  rw [phase_step,row_away (by omega : s.pos.2≠Y)] at hp
  by_cases he : (step s).pos.2=Y
  · have hm : (step s).dir=.south ∧ (step s).pos.1=s.pos.1 := by
      rcases move_y s with hh|hh|hh
      · omega
      · exact hh.2
      · omega
    rw [whereAt_here he,hm.1,hm.2] at hp
    rw [tape_cross (by unfold cross; omega)]
    have hc := mark_incoming X he (by rw [hm.1]; rfl)
    rw [phase_step,hm.2] at hc
    exact Safe.enterDown hc hp
  rw [whereAt_above (by omega : Y<(step s).pos.2)] at hp
  rw [tape_same (by unfold cross; omega)]
  exact hp

theorem Trace.here (hv : s.dir.horizontal=false)
    (hy : s.pos.2=Y)
    (hp : Trace X Y (step (step s)) n) : Trace X Y s (n+2) := by
  have hh := moves_horizontally hv
  obtain ⟨z,hrow,hx,hc,he,ht,hl⟩ := hop X n hy hv
  unfold Trace at hp ⊢
  rw [phase_step,phase_step,hrow] at hp
  rw [whereAt_here hy,
    tape_same (Y:=Y) (s:=s) (by unfold cross; omega),
    tape_same (Y:=Y+1) (s:=s) (by unfold cross; omega)]
  cases ho : z.up with
  | false =>
    rw [ho] at he
    simp only [Bool.false_eq_true,↓reduceIte] at he
    rw [whereAt_below (by omega : (step (step s)).pos.2<Y)] at hp
    rw [tape_cross (Y:=Y) (by unfold cross; omega),hx,
      tape_same (Y:=Y+1) (by unfold cross; omega)]
    exact Safe.exitDown hl ht ho hp
  | true =>
    rw [ho] at he
    simp only [↓reduceIte] at he
    rw [whereAt_above (by omega : Y<(step (step s)).pos.2)] at hp
    rw [tape_same (Y:=Y) (by unfold cross; omega),
      tape_cross (Y:=Y+1) (by unfold cross; omega),hx]
    exact Safe.exitUp hl ht ho hc hp

theorem passage (hv : s.pos.2=Y → s.dir.horizontal=false) : Trace X Y s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact Safe.stop _ _ _ _
    | succ n =>
      by_cases hy : s.pos.2=Y
      · have hd := hv hy
        have hh := moves_horizontally hd
        cases n with
        | zero =>
          unfold Trace
          rw [tape_same (Y:=Y) (by unfold cross; omega),
            tape_same (Y:=Y+1) (by unfold cross; omega)]
          exact Safe.stop _ _ _ _
        | succ n =>
          apply Trace.here hd hy
          apply ih n (by omega)
          intro _
          rw [heading_step,heading_step,Bool.not_not,hd]
      have htrace : Trace X Y (step s) n := by
        apply ih n (by omega)
        intro h
        rcases move_y s with hm|hm|hm
        · rw [hm.2.1]; rfl
        · rw [hm.2.1]; rfl
        · omega
      by_cases h : s.pos.2<Y
      · exact htrace.below h
      · exact htrace.above (by omega)

theorem row_charge (X : Int) (n : Nat) (hy : s.pos.2<Y) :
    charge (tape X Y s n) ≤ charge (tape X (Y+1) s n) + 6 + 11 * tax X Y s n := by
  have h := passage (n:=n) (Y:=Y) (X:=X) (s:=s) (by omega)
  unfold Trace at h
  rw [whereAt_below hy] at h
  simp only [Safe] at h
  have := (row_bound (phase X Y s) (Row.read X Y s)).1
  omega

end LangtonsAnt.StripFive.Leak
