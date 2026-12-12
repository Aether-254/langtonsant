import StripFiveTrace

/-!
# A quantitative crossing inequality in a five-column strip

For a cut with at most H reachable rows on one side, all but at
most two of its crossings are grouped into at most 6H return pairs.
A completed return whose endpoints are three columns apart consumes
five of these units instead of one.
-/

namespace LangtonsAnt.StripFive
open StripFour (cross)
open StripRow (view view_step view_run)

variable {X Y : Int} {H n : Nat} {s : State}

theorem word_empty (X : Int) (h : ∀ i, i≤n → (run s i).pos.2<Y) :
    word X Y s n = [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h₀ : s.pos.2<Y := h 0 (by omega)
    have h₁ : (step s).pos.2<Y := h 1 (by omega)
    rw [word_same (by unfold cross; omega)]
    apply ih
    intro i hi
    have := h (1+i) (by omega)
    rw [run_add] at this
    exact this

/-- There is no upper boundary or stopping-time assumption. -/
theorem row_charge (hb : Band X s n) (hy : s.pos.2<Y) :
    charge (word X Y s n) ≤ charge (word X (Y+1) s n) +
      (price (phase X Y s) (Row.read X Y s)).base := by
  have hp := passage (Y:=Y) hb (by omega)
  unfold Trace at hp
  rw [place_below hy] at hp
  exact hp.balance

theorem charge_bound (hb : Band X s n) (hy : s.pos.2<Y)
    (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    charge (word X Y s n) ≤ 6*H := by
  induction H generalizing Y with
  | zero =>
    rw [word_empty X (by simpa using hr)]
    exact Nat.zero_le _
  | succ H ih =>
    have hu := ih (Y:=Y+1) (by omega) (by intro i hi; have := hr i hi; omega)
    have hb' := row_charge hb hy
    have hp := (row_bound (phase X Y s) (Row.read X Y s)).1
    omega

theorem below_limit (hb : Band X s n) (hy : s.pos.2<Y)
    (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    (word X Y s n).length ≤ 12*H+1 := by
  have := charge_bound hb hy hr
  have := charge_length (word X Y s n)
  omega

theorem upper_limit (hb : Band X s n)
    (hr : ∀ i, i≤n → (run s i).pos.2 < Y+(H:Int)) :
    (word X Y s n).length ≤ 12*H+2 := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    by_cases h₀ : s.pos.2<Y
    · have := below_limit hb h₀ hr
      omega
    have ht : ∀ i, i≤n → (run (step s) i).pos.2 < Y+(H:Int) := by
      intro i hi
      have := hr (1+i) (by omega)
      rw [run_add] at this
      exact this
    by_cases h₁ : (step s).pos.2<Y
    · rw [word_cross (by unfold cross; omega),List.length_cons]
      have := below_limit hb.tail h₁ ht
      omega
    rw [word_same (by unfold cross; omega)]
    exact ih hb.tail ht

theorem Band.flipY (h : Band X s n) : Band X (view true true s) n := by
  intro i hi
  rw [view_run]
  exact h i hi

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

theorem lower_limit (hb : Band X s n)
    (hr : ∀ i, i≤n → Y-(H:Int) ≤ (run s i).pos.2) :
    (word X Y s n).length ≤ 12*H+2 := by
  rw [← word_flipY]
  apply upper_limit hb.flipY
  intro i hi
  rw [view_run]
  change -(run s i).pos.2 < 1-Y+(H:Int)
  have := hr i hi
  omega

theorem crossings {L U : Nat} (hb : Band X s n)
    (hr : ∀ i, i≤n → Y-(L:Int) ≤ (run s i).pos.2 ∧ (run s i).pos.2 < Y+(U:Int)) :
    (word X Y s n).length ≤ 12 * min L U + 2 := by
  have hl := lower_limit (Y:=Y) (H:=L) hb (fun i hi => (hr i hi).1)
  have hu := upper_limit (Y:=Y) (H:=U) hb (fun i hi => (hr i hi).2)
  omega

end LangtonsAnt.StripFive
