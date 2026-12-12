import StripFourSave

/-!
# A four-column strip saves 150 positions for heights at least 13

Split the rectangle at the starting row. The depth parameters of the
two halves sum to twelve. Their lower saving bounds telescope to the
starting row and pay the entire time spent there, plus 117 moves.
-/

namespace LangtonsAnt.StripFour
namespace Tariff
open StripRow (view view_step view_run point signed)

variable {X Y B : Int} {s : State} {n i H : Nat}

def above (Y : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => above Y (step s) n + if Y≤s.pos.2 then 1 else 0

theorem above_split (Y : Int) (s : State) (n : Nat) :
    above Y s n = time Y s n + above (Y+1) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [above,time,above,ih]
    split <;> split <;> split <;> omega

theorem partition (Y : Int) (s : State) (n : Nat) :
    n = above (Y+1) s n + time Y s n + above (1-Y) (view true true s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have he := ih (step s)
    rw [above,time,above,view_step]
    have ht : (view true true s).pos.2= -s.pos.2 := rfl
    rw [ht]
    split <;> split <;> split <;> omega

theorem above_empty (X : Int) (h : ∀ i, i≤n → (run s i).pos.2<Y) :
    above Y s n=0 ∧ word X Y s n=[] := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h₀ : s.pos.2<Y := h 0 (by omega)
    have h₁ : (step s).pos.2<Y := h 1 (by omega)
    obtain ⟨ha,hw⟩ := ih (s:=step s) (by
      intro i hi
      have he := h (1+i) (by omega)
      rw [run_add] at he
      exact he)
    rw [above,ha,ite_eq_right (Int.not_le.mpr h₀),word_same (by unfold cross; omega),hw]
    exact ⟨rfl,rfl⟩

theorem above_time (hb : Band X s n) (hy : s.pos.2<Y)
    (ht : ∀ j, j≤n → (run s j).pos.2<Y+(H:Int)) (hi : i≤12) (hd : i≤H) :
    above Y s n + (upper X Y s n).fee i ≤ 34*H := by
  induction H generalizing i Y with
  | zero =>
    have he : ∀ j, j≤n → (run s j).pos.2<Y := by simpa using ht
    obtain ⟨hm,hw⟩ := above_empty X he
    rw [hm,show i=0 by omega]
    unfold upper
    rw [hw]
    split <;> exact Nat.le_refl 0
  | succ H ih =>
    have he := ih (i:=i-1) (Y:=Y+1) (by omega)
      (fun j hj => by have := ht j hj; omega) (by omega) (by omega)
    have hr := row_save hb hy hi
    rw [above_split]
    omega

theorem tall_moves (hb : Band X s n) (hH : 13≤H)
    (hr : ∀ j, j≤n → B≤(run s j).pos.2 ∧ (run s j).pos.2<B+(H:Int)) :
    n+151 ≤ 34*H := by
  let Y := s.pos.2
  let D := (Y-B).toNat
  let U := H-1-D
  let i := min 12 D
  have h₀ : B≤Y ∧ Y<B+(H:Int) := hr 0 (by omega)
  have hD : (D:Int)=Y-B := by unfold D; omega
  have hU : (U:Int)=B+(H:Int)-1-Y := by unfold U; omega
  have hi : i≤12 ∧ i≤D ∧ 12-i≤U := by unfold i; omega
  have hu := above_time (Y:=Y+1) (H:=U) (i:=12-i) hb (by unfold Y; omega)
    (fun j hj => by have := hr j hj; omega) (by omega) hi.2.2
  have hl := above_time (Y:=1-Y) (H:=D) (i:=i) hb.flipY
    (by change -Y < 1-Y; omega)
    (by
      intro j hj
      rw [view_run]
      change -(run s j).pos.2 < 1-Y+(D:Int)
      have := hr j hj
      omega) hi.1 hi.2.1
  rw [←lower_as_upper] at hl
  have hc := center_save hb (Y:=Y) rfl hi.1
  have hp := partition Y s n
  omega

end Tariff

variable {X B : Int} {s : State} {n H : Nat}

theorem rectangle_tall (hH : 13≤H)
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3)
    (hr : ∀ i, i<n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) :
    n+150 ≤ 34*H := by
  cases n with
  | zero => omega
  | succ n =>
    have he := Tariff.tall_moves (s:=s) (X:=X) (B:=B) (n:=n)
      (fun i hi => hb i (by omega)) hH (fun i hi => hr i (by omega))
    omega

theorem escape_tall (s : State) (X B : Int) (H : Nat) (hH : 13≤H) :
    ∃ i, i≤34*H-150 ∧
      ((run s i).pos.1<X ∨ X+3<(run s i).pos.1 ∨
        (run s i).pos.2<B ∨ B+(H:Int)≤(run s i).pos.2) := by
  let N := 34*H-150
  by_cases h : ∀ i, i<N+1 →
      X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 ∧
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)
  · have he := rectangle_tall (s:=s) (X:=X) (B:=B) (n:=N+1) hH
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
    unfold N at he
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripFour
