import TurnScaled

/-!
# Executable turn-cost decoding

Both decoders use only the initial state, the final board and a
duplicate-free list covering the changes. The scaled decoder requires
only the square condition, and reads a fourfold price before dividing.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

def turnTotal (G : TurnToll) (s : State) : Nat → Int
  | 0 => 0
  | n+1 => turnTotal G s n + G (run s n).pos (run s n).dir ((run s n).board (run s n).pos)

def readTurn (m : Int) (G : TurnToll) (s : State) (c : Board) (xs : List Point) : Int :=
  via m (turnWeights m (axisParity s) G) (turnPotential m (axisParity s) G) s c xs

theorem turn_run {m : Int} (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs)
    {G : TurnToll} {W : Point → Int} {P : Toll} (h : TurnLaw m (axisParity s) G W P) :
    via m W P s (run s n).board xs = turnTotal G s n % m := by
  let H := fun r : State => -P r.pos r.dir
  have ht : (turnTotal G s n + H (run s n) - H s -
      bill W s.board (run s n).board xs) % m = 0 := by
    apply ledger s m W H (turnTotal G s) (by rfl) _ n hd (records_of_covers hc)
    intro k
    rw [turnTotal,show ∀ a b : Int, a+b-a=b by intros;omega,run_succ]
    have he : axisParity (run s k) = axisParity s % 2 := by
      rw [axisParity_run]
      simp [axisParity]
    exact Int.emod_eq_zero_of_dvd (h _ (run s k).dir he ((run s k).board (run s k).pos))
  unfold via
  rw [frame_run s n hd hc]
  dsimp only
  symm
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  apply carry (Int.dvd_of_emod_eq_zero ht)
  unfold H
  omega

theorem readTurn_run {m : Int} {G : TurnToll}
    (s : State) (n : Nat) {xs : List Point} (hd : xs.Nodup)
    (hc : Covers s.board (run s n).board xs)
    (hl : Solvable m (axisParity s) G) (hh : SpinRule m (axisParity s) G) :
    readTurn m G s (run s n).board xs = turnTotal G s n % m :=
  turn_run s n hd hc (turn_sufficient hl hh)

def readScaled (m : Int) (G : TurnToll) (s : State) (c : Board) (xs : List Point) : Int :=
  readTurn (4*m) (scaled 4 G) s c xs / 4

theorem total_scaled (k : Int) (G : TurnToll) (s : State) (n : Nat) :
    turnTotal (scaled k G) s n = k * turnTotal G s n := by
  induction n with
  | zero => simp [turnTotal]
  | succ n ih =>
    rw [turnTotal,turnTotal,ih,Int.mul_add]
    rfl

theorem readScaled_run {m : Int} {G : TurnToll}
    (s : State) (n : Nat) {xs : List Point} (hd : xs.Nodup)
    (hc : Covers s.board (run s n).board xs) (hh : SpinRule m (axisParity s) G) :
    readScaled m G s (run s n).board xs = turnTotal G s n % m := by
  unfold readScaled
  rw [readTurn_run s n hd hc (clear_four m _ G) (scaled_spin hh 4),total_scaled,
    Int.mul_emod_mul_of_pos _ _ (by decide),Int.mul_ediv_cancel_left _ (by decide)]

end LangtonsAnt.ReadClock
