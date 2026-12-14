import ClockCriterion
import ReadTimes

/-!
# Reading the accumulated cost of an arbitrary observation window

The square test yields an executable endpoint decoder. In particular,
all integer weights depending on just one coordinate have a clock
modulo eight. The bound eight is sharp for a single row or column.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

def total (C : Point → Int) (s : State) : Nat → Int
  | 0 => 0
  | n+1 => total C s n + C (run s n).pos

def value (m : Int) (C : Point → Int) (s t : State) (xs : List Point) : Int :=
  (potential C t.pos t.dir - potential C s.pos s.dir +
    bill (weights (axisParity s) C) s.board t.board xs) % m

theorem total_run {m : Int} {C : Point → Int} (h : SquareRule m C)
    (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    total C s n % m = value m C s (run s n) xs := by
  let W := weights (axisParity s) C
  let H := fun r : State => -potential C r.pos r.dir
  have ht : (total C s n + H (run s n) - H s -
      bill W s.board (run s n).board xs) % m = 0 := by
    apply ledger s m W H (total C s) (by rfl) _ n hd (records_of_covers hc)
    intro k
    rw [total,show ∀ a b : Int, a+b-a=b by intros;omega,run_succ]
    have he : axisParity (run s k) = axisParity s % 2 := by
      rw [axisParity_run]
      simp [axisParity]
    exact sufficient (axisParity s) h _ (run s k).dir he ((run s k).board (run s k).pos)
  unfold value
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  apply carry (Int.dvd_of_emod_eq_zero ht)
  unfold W H
  omega

def readCost (m : Int) (C : Point → Int) (s : State) (c : Board) (xs : List Point) : Int :=
  value m C s (frame s c xs) xs

theorem readCost_run {m : Int} {C : Point → Int} (h : SquareRule m C)
    (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readCost m C s (run s n).board xs = total C s n % m := by
  unfold readCost
  rw [frame_run s n hd hc,total_run h s n hd hc]

theorem readCost_window {m : Int} {C : Point → Int} (h : SquareRule m C)
    (s : State) (T n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers (run s T).board (run s (T+n)).board xs) :
    readCost m C (run s T) (run s (T+n)).board xs = total C (run s T) n % m := by
  rw [run_add] at hc ⊢
  exact readCost_run h _ _ hd hc

def axial (b : Bool) (f : Int → Int) (q : Point) : Int := f (coord b q)

theorem axial_rule (b : Bool) (f : Int → Int) : SquareRule 8 (axial b f) := by
  intro x y
  apply Int.dvd_of_emod_eq_zero
  cases b <;> simp [axial,coord] <;> omega

theorem axial_run (b : Bool) (f : Int → Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readCost 8 (axial b f) s (run s n).board xs = total (axial b f) s n % 8 :=
  readCost_run (axial_rule b f) s n hd hc

theorem sharp_axial (a : Int) (b : Bool) (i : Int) :
    (∃ W P, Additive 8 a (axial b (delta i)) W P) ∧
    ∀ m W P, Additive m a (axial b (delta i)) W P → m ∣ 8 := by
  refine ⟨(classification _ _ _).mpr (axial_rule _ _),?_⟩
  intro m W P h
  apply carry (necessary h i i)
  cases b <;> simp [axial,coord,delta] <;> (repeat' first | split | omega)

end LangtonsAnt.ReadClock
