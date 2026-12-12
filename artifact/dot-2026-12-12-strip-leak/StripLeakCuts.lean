import StripLeakTrace

/-!
# Charging exterior positions to pairs of cuts

An exterior query below the lower cut cannot also be above the upper
cut. This remains true when the cuts coincide, which covers the
unpaired middle cut.
-/

namespace LangtonsAnt.StripFive.Leak
open StripFour (cross)
open StripRow (view view_step view_run)

variable {X Y Z : Int} {s : State} {n H : Nat}

theorem tape_count (X Y : Int) (s : State) (n : Nat) :
    (StripFour.word X Y s n).length = (tape X Y s n).length := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [StripFour.word,tape]
    split <;> simp only [List.length_cons,ih]

theorem charge_bound (X : Int) (hy : s.pos.2<Y)
    (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    charge (tape X Y s n) ≤ 6*H + 11*above X Y s n := by
  induction H generalizing Y with
  | zero =>
    have ht : tape X Y s n=[] := by
      rw [←List.length_eq_zero_iff,←tape_count]
      have hz : ∀ i, i≤n → (run s i).pos.2<Y := by simpa using hr
      clear hy hr
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
        have h₀ : s.pos.2<Y := hz 0 (by omega)
        have h₁ : (step s).pos.2<Y := hz 1 (by omega)
        rw [StripFour.word_same (by unfold cross; omega)]
        apply ih
        intro i hi
        have := hz (1+i) (by omega)
        rw [run_add] at this
        exact this
    rw [ht]
    exact Nat.zero_le _
  | succ H ih =>
    have hu := ih (Y:=Y+1) (by omega) (by intro i hi; have := hr i hi; omega)
    have hp := row_charge X n hy
    rw [above_split]
    omega

theorem below_limit (X : Int) (hy : s.pos.2<Y)
    (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    (StripFour.word X Y s n).length ≤ 12*H+1 + 22*above X Y s n := by
  rw [tape_count]
  have := charge_bound X hy hr
  have := charge_length (tape X Y s n)
  omega

theorem upper_limit (X : Int) (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    (StripFour.word X Y s n).length ≤ 12*H+2 + 22*above X Y s n := by
  induction n generalizing s with
  | zero => simp [StripFour.word]
  | succ n ih =>
    by_cases h₀ : s.pos.2<Y
    · have := below_limit X h₀ hr
      omega
    have ht : ∀ i, i≤n → (run (step s) i).pos.2 < Y+(H:Int) := by
      intro i hi
      have := hr (1+i) (by omega)
      rw [run_add] at this
      exact this
    have hm : above X Y (step s) n ≤ above X Y s (n+1) := by
      unfold above
      rw [debit]
      omega
    by_cases h₁ : (step s).pos.2<Y
    · rw [StripFour.word_cross (by unfold cross; omega),List.length_cons]
      have := below_limit X h₁ ht
      omega
    rw [StripFour.word_same (by unfold cross; omega)]
    have := ih ht
    omega

theorem lower_limit (X : Int) (hr : ∀ i, i≤n → Y-(H:Int) ≤ (run s i).pos.2) :
    (StripFour.word X Y s n).length ≤ 12*H+2 + 22*above X (1-Y) (view true true s) n := by
  rw [←StripFour.word_flipY]
  apply upper_limit
  intro i hi
  rw [view_run]
  change -(run s i).pos.2 < 1-Y+(H:Int)
  have := hr i hi
  omega

theorem disjoint (X : Int) (hy : Y≤Z) (s : State) (n : Nat) :
    above X (1-Y) (view true true s) n + above X Z s n ≤ outside X s n := by
  unfold above outside
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [debit,debit,debit,view_step]
    have hx : (view true true s).pos.1=s.pos.1 := rfl
    have hu : (view true true s).pos.2= -s.pos.2 := rfl
    simp only [hx,hu,decide_eq_true_eq,true_and]
    by_cases h : inside X s.pos.1 <;> simp [h] <;>
      (try split) <;> (try split) <;> omega

theorem pair (X : Int) (hy : Y≤Z)
    (hr : ∀ i, i≤n → Y-(H:Int)≤(run s i).pos.2 ∧ (run s i).pos.2<Z+(H:Int)) :
    (StripFour.word X Y s n).length + (StripFour.word X Z s n).length ≤
      24*H+4 + 22*outside X s n := by
  have hl := lower_limit X (Y:=Y) (H:=H) (fun i hi => (hr i hi).1)
  have hu := upper_limit X (Y:=Z) (H:=H) (fun i hi => (hr i hi).2)
  have := disjoint X hy s n
  omega

end LangtonsAnt.StripFive.Leak
