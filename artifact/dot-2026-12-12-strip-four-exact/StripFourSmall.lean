import StripFourShortScan
import StripFourTall

/-!
# Exact four-column upper bounds for the remaining heights

The low profile tracks the exact number of rows below the start.
With i=d+1, its terminal price is zero. The high profile uses the
complementary index and finishes at 12−H. The corresponding terminal
price is exactly the correction from the tall-box formula.
-/

namespace LangtonsAnt.StripFour.Tariff.Short
open StripRow (view view_axis view_run)
open Return

variable {X Y : Int} {s : State} {n i H : Nat} {a : Rate}

def code (X Y : Int) (s : State) (n : Nat) : List Bool :=
  if axisParity s=(X+Y)%2 then word X Y s n else (word X Y s n).map Bool.not

def opposite (X Y : Int) (s : State) (n : Nat) : List Bool :=
  (code X Y s n).map Bool.not

theorem code_flip (X Y : Int) (s : State) (n : Nat) :
    code (-X-3) Y (view false false s) n = code X Y s n := by
  unfold code
  rw [view_axis,word_flipX,List.map_map,show Bool.not ∘ Bool.not=id by
    funext x; cases x <;> rfl,List.map_id]
  split <;> split <;> first | rfl | unfold axisParity at *; omega

theorem code_opp (X Y : Int) (s : State) (n : Nat) :
    code X (1-Y) (view true true s) n = opposite X Y s n := by
  unfold opposite code
  rw [view_axis,word_flipY]
  split <;> split <;> first | rfl | (unfold axisParity at *; omega) |
    rw [List.map_map,show Bool.not ∘ Bool.not=id by funext x; cases x <;> rfl,List.map_id]

theorem Good.direct (g : Good a) (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2<Y) : (a.walk (word X Y s n)).live=true := by
  have h := accepted hb ha hy
  cases he : word X Y s n with
  | nil => exact g.live
  | cons x l =>
    rw [he,Trie.accept,Bool.and_eq_true] at h
    exact cover_sound (l:=l) (g.cover x) h.2 (tail_accepted hb ha hy he)

theorem Good.admit_code (g : Good a) (hb : Band X s n) (hy : s.pos.2<Y) :
    (a.walk (code X Y s n)).live=true := by
  unfold code
  split
  · exact g.direct hb (by assumption) hy
  rw [←word_flipX]
  apply g.direct hb.flipX _ hy
  rw [view_axis]
  unfold axisParity at *
  omega

private theorem Good.aligned (g : Good a) (hb : Band X s n)
    (ha : axisParity s=(X+Y)%2) (hy : s.pos.2<Y) (hi : i≤12) :
    (a.walk (code X Y s n)).fee i + time Y s n ≤
      (a.walk (code X (Y+1) s n)).fee (i-1)+34 := by
  have hl := g.admit_code hb hy
  have hu := g.admit_code hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [code,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  have hp := project hb ha (by intro he; omega)
  unfold Project at hp
  rw [place_below hy] at hp
  have hid : swap false=id := rfl
  have hs := hp.sound (g.checked _) (by rw [hid,List.map_id]; exact hl) hu
  rw [hid,List.map_id,Nat.zero_add] at hs
  exact read_test hs hi

theorem Good.row (g : Good a) (hb : Band X s n) (hy : s.pos.2<Y) (hi : i≤12) :
    (a.walk (code X Y s n)).fee i + time Y s n ≤
      (a.walk (code X (Y+1) s n)).fee (i-1)+34 := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact g.aligned hb ha hy hi
  rw [←code_flip,←code_flip X (Y+1),←time_flipX]
  apply g.aligned hb.flipX _ hy hi
  rw [view_axis]
  unfold axisParity at *
  omega

theorem Good.side (g : Good a) (hb : Band X s n) (hy : s.pos.2<Y)
    (ht : ∀ j, j≤n → (run s j).pos.2<Y+(H:Int)) (hi : i≤12) :
    above Y s n + (a.walk (code X Y s n)).fee i ≤ 34*H+a.fee (i-H) := by
  induction H generalizing i Y with
  | zero =>
    have he : ∀ j, j≤n → (run s j).pos.2<Y := by simpa using ht
    obtain ⟨hm,hw⟩ := above_empty X he
    simp [code,hw,hm,Rate.walk]
  | succ H ih =>
    have he := ih (i:=i-1) (Y:=Y+1) (by omega)
      (fun j hj => by have := ht j hj; omega) (by omega)
    have hr := g.row hb hy hi
    rw [above_split]
    rw [show i-1-H=i-(H+1) by omega] at he
    omega

private theorem scan_here (r : Row) (d x : Bool) :
    scan true 48 Low.rate High.rate r (.here d x) 0=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  cases d <;> cases x
  · exact h.1.2.2.1
  · exact h.1.2.2.2
  · exact h.1.2.1.1
  · exact h.1.2.1.2

private theorem scan_below (r : Row) (x : Bool) :
    scan true 48 (Low.rate.next (!x)) High.rate r .below 1=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  cases x
  · exact h.2.1.2
  · exact h.2.1.1

private theorem scan_above (r : Row) (x : Bool) :
    scan true 48 Low.rate (High.rate.next x) r .above 1=true := by
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  cases x
  · exact h.2.2.1
  · exact h.2.2.2

theorem center_test (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2=Y)
    (hl : (Low.rate.walk ((word X Y s n).map Bool.not)).live=true)
    (hu : (High.rate.walk ((word X (Y+1) s n).map Bool.not)).live=true) :
    test true (Low.rate.walk ((word X Y s n).map Bool.not))
      (High.rate.walk ((word X (Y+1) s n).map Bool.not)) (time Y s n)=true := by
  by_cases hv : s.dir.horizontal=false
  · have hp := project hb ha (fun _ => hv)
    unfold Project at hp
    rw [place_here hy] at hp
    rw [←Nat.zero_add (time Y s n)]
    exact hp.sound (scan_here _ _ _) hl hu
  cases n with
  | zero =>
    exact (Path.stop (Row.read X Y s) (.here true false)).sound (scan_here _ _ _) hl hu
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
      rw [Nat.add_comm (time Y (step s) n) 1]
      exact hp.sound (scan_above _ (!(label X s.pos.1))) hl hu
    · rw [place_below (by omega : (step s).pos.2<Y)] at hp
      rw [word_cross (Y:=Y) (by unfold cross; omega)] at hl ⊢
      rw [word_same (Y:=Y+1) (by unfold cross; omega)] at hu ⊢
      rw [Nat.add_comm (time Y (step s) n) 1]
      exact hp.sound (scan_below _ (label X s.pos.1)) hl hu


private theorem center_aligned (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2=Y) (hi : i≤12) :
    117 + time Y s n ≤ (Low.rate.walk (opposite X Y s n)).fee i +
      (High.rate.walk (code X (Y+1) s n)).fee (12-i) := by
  have hl := low_good.admit_code hb.flipY (Y:=1-Y)
    (by change -s.pos.2<1-Y; omega)
  rw [code_opp] at hl
  have hu := high_good.admit_code hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [opposite,code,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  exact read_test (center_test hb ha hy hl hu) hi

theorem center (hb : Band X s n) (hy : s.pos.2=Y) (hi : i≤12) :
    117 + time Y s n ≤ (Low.rate.walk (opposite X Y s n)).fee i +
      (High.rate.walk (code X (Y+1) s n)).fee (12-i) := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact center_aligned hb ha hy hi
  have he := center_aligned (Y:=Y) hb.flipX (by
    rw [view_axis]
    unfold axisParity at *
    omega) hy hi
  unfold opposite at he ⊢
  rw [code_flip,code_flip,time_flipX] at he
  exact he

end LangtonsAnt.StripFour.Tariff.Short

namespace LangtonsAnt.StripFour
open Tariff Tariff.Short

def capacity : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 18
  | 3 => 28
  | 4 => 46
  | 5 => 64
  | 6 => 86
  | 7 => 104
  | 8 => 146
  | 9 => 156
  | 10 => 206
  | 11 => 224
  | 12 => 266
  | h => 34*h-150

theorem high_terminal : ∀ h : Fin 13,
    High.rate.fee (12-h.val) + 34*h.val = 150 + capacity h.val := by decide +kernel

theorem low_terminal : Low.rate.fee 1=0 := by rfl

variable {s : State} {B X : Int} {H n : Nat}

theorem short_moves (hb : Band X s n) (hH : H≤12)
    (hr : ∀ j, j≤n → B≤(run s j).pos.2 ∧ (run s j).pos.2<B+(H:Int)) :
    n+1 ≤ capacity H := by
  let Y := s.pos.2
  let D := (Y-B).toNat
  let U := H-1-D
  have h₀ : B≤Y ∧ Y<B+(H:Int) := hr 0 (by omega)
  have hD : (D:Int)=Y-B := by unfold D; omega
  have hU : (U:Int)=B+(H:Int)-1-Y := by unfold U; omega
  have hu := high_good.side (Y:=Y+1) (H:=U) (i:=12-(D+1)) hb (by unfold Y; omega)
    (fun j hj => by have := hr j hj; omega) (by omega)
  have hl := low_good.side (Y:=1-Y) (H:=D) (i:=D+1) hb.flipY
    (by change -Y < 1-Y; omega)
    (by
      intro j hj
      rw [StripRow.view_run]
      change -(run s j).pos.2 < 1-Y+(D:Int)
      have := hr j hj
      omega) (by omega)
  rw [code_opp,show D+1-D=1 by omega,low_terminal] at hl
  rw [show 12-(D+1)-U=12-H by omega] at hu
  have hc := center hb (Y:=Y) (i:=D+1) rfl (by omega)
  have hp := partition Y s n
  have ht : High.rate.fee (12-H) + 34*H = 150 + capacity H :=
    high_terminal ⟨H,by omega⟩
  omega

theorem capacity_tall (hH : 13≤H) : capacity H=34*H-150 := by
  have he : ∃ k, H=k+13 := ⟨H-13,by omega⟩
  obtain ⟨k,rfl⟩ := he
  rfl

theorem rectangle_max
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3)
    (hr : ∀ i, i<n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) :
    n ≤ capacity H := by
  by_cases hH : 13≤H
  · rw [capacity_tall hH]
    have := rectangle_tall hH hb hr
    omega
  cases n with
  | zero => omega
  | succ n =>
    exact short_moves (s:=s) (X:=X) (B:=B) (n:=n)
      (fun i hi => hb i (by omega)) (by omega) (fun i hi => hr i (by omega))

end LangtonsAnt.StripFour
