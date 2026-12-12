import StripFourInkCost
import StripFourSmall

/-!
# A local charge against the initial row mask

Parameter p=false charges black cells. Either reflection complements
the board, so p toggles. Crossing to the next cut, in contrast, only
switches the orientation of the return language.
-/

namespace LangtonsAnt.StripFour.Tariff.Ink
open Short (code opposite code_flip code_opp)
open StripRow (view view_axis view_run point signed tint)

variable {X Y : Int} {s : State} {n : Nat}

def charge (p : Bool) (X Y : Int) (s : State) := count p (Row.read X Y s)

def top (p : Bool) (X Y : Int) (s : State) (n : Nat) :=
  score (if axisParity s=(X+Y)%2 then p else !p) (code X Y s n)

def base (p : Bool) (X Y : Int) (s : State) (n : Nat) :=
  score (if axisParity s=(X+Y)%2 then p else !p) (opposite X Y s n)

theorem top_flip (p : Bool) (X Y : Int) (s : State) (n : Nat) :
    top (!p) (-X-3) Y (view false false s) n = top p X Y s n := by
  unfold top
  rw [view_axis,code_flip]
  split <;> split <;> first | rfl | (unfold axisParity at *; omega) | rw [Bool.not_not]

theorem base_flip (p : Bool) (X Y : Int) (s : State) (n : Nat) :
    base (!p) (-X-3) Y (view false false s) n = base p X Y s n := by
  unfold base opposite
  rw [view_axis,code_flip]
  split <;> split <;> first | rfl | (unfold axisParity at *; omega) | rw [Bool.not_not]

theorem top_opp (p : Bool) (X Y : Int) (s : State) (n : Nat) :
    top (!p) X (1-Y) (view true true s) n = base p X Y s n := by
  unfold top base
  rw [view_axis,code_opp]
  split <;> split <;> first | rfl | (unfold axisParity at *; omega) | rw [Bool.not_not]

theorem charge_flip (p : Bool) (X Y : Int) (s : State) :
    charge (!p) (-X-3) Y (view false false s) = charge p X Y s := by
  simp [charge,count,Row.read,view,point,signed,tint,
    show -(-X-3)=X+3 by omega,show -(-X-3+1)=X+2 by omega,
    show -(-X-3+2)=X+1 by omega]
  omega

theorem admit_code (hb : Band X s n) (hy : s.pos.2<Y) :
    (rate.walk (code X Y s n)).live=true := by
  have hd {a : State} {Z : Int} (hb : Band Z a n) (ha : axisParity a=(Z+Y)%2)
      (hy : a.pos.2<Y) : (rate.walk (word Z Y a n)).live=true := by
    have h := accepted hb ha hy
    cases he : word Z Y a n with
    | nil => rfl
    | cons x l =>
      rw [he,Trie.accept,Bool.and_eq_true] at h
      exact cover_sound (l:=l) (coverage x) h.2 (tail_accepted hb ha hy he)
  unfold code
  split
  · exact hd hb (by assumption) hy
  rw [←word_flipX]
  apply hd hb.flipX _ hy
  rw [view_axis]
  unfold axisParity at *
  omega

private theorem direct_row (p : Bool) (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2<Y) :
    top p X Y s n + time Y s n ≤ top p X (Y+1) s n + 30*charge p X Y s := by
  have hl := admit_code hb hy
  have hu := admit_code hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [top,code,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  have hp := project hb ha (by intro he; omega)
  unfold Project at hp
  rw [place_below hy] at hp
  exact row p hp hl hu

theorem row_value (p : Bool) (hb : Band X s n) (hy : s.pos.2<Y) :
    top p X Y s n + time Y s n ≤ top p X (Y+1) s n + 30*charge p X Y s := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact direct_row p hb ha hy
  have he := direct_row (!p) (Y:=Y) hb.flipX (by
    rw [view_axis]
    unfold axisParity at *
    omega) hy
  rw [top_flip,top_flip,time_flipX,charge_flip] at he
  exact he

private theorem direct_center (p : Bool) (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2=Y) :
    59+time Y s n ≤ base p X Y s n + top p X (Y+1) s n + 30*charge p X Y s := by
  have hl := admit_code hb.flipY (Y:=1-Y) (by change -s.pos.2<1-Y; omega)
  rw [code_opp] at hl
  have hu := admit_code hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [top,base,opposite,code,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  by_cases hv : s.dir.horizontal=false
  · have hp := project hb ha (fun _ => hv)
    unfold Project at hp
    rw [place_here hy] at hp
    exact center p hp hl hu
  cases n with
  | zero => exact center p (Path.stop (Row.read X Y s) (.here true false)) hl hu
  | succ n =>
    have hm : (step s).pos.2=Y+1 ∨ (step s).pos.2=Y-1 := by
      cases hs : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hs,hc,Direction.horizontal,turn,Direction.left,Direction.right,move,hy] at hv ⊢
    have hp := project hb.tail ((axisParity_step s).trans ha) (by intro he; omega)
    unfold Project at hp
    rw [time,ite_eq_left hy]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rcases hm with ht|ht
    · rw [place_above (by omega : Y<(step s).pos.2)] at hp
      rw [word_same (Y:=Y) (by unfold cross; omega)] at hl ⊢
      rw [word_cross (Y:=Y+1) (by unfold cross; omega),List.map_cons] at hu ⊢
      exact depart_high p hp hl hu
    · rw [place_below (by omega : (step s).pos.2<Y)] at hp
      rw [word_cross (Y:=Y) (by unfold cross; omega)] at hl ⊢
      rw [word_same (Y:=Y+1) (by unfold cross; omega)] at hu ⊢
      exact depart_low p hp hl hu

theorem center_value (p : Bool) (hb : Band X s n) (hy : s.pos.2=Y) :
    59+time Y s n ≤ base p X Y s n + top p X (Y+1) s n + 30*charge p X Y s := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact direct_center p hb ha hy
  have he := direct_center (!p) (Y:=Y) hb.flipX (by
    rw [view_axis]
    unfold axisParity at *
    omega) hy
  rw [base_flip,top_flip,time_flipX,charge_flip] at he
  exact he

end LangtonsAnt.StripFour.Tariff.Ink
