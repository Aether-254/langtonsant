import SixteenClock
import BoardTraceDecode

/-!
# Reading total and local times without the final pose

The input is the initial state, the ending board and a duplicate-free
finite list covering the board changes. For local time also supply the
site to probe. None of the functions simulates a step of the trajectory.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace DiagonalStrip

def frame (s : State) (c : Board) (xs : List Point) : State :=
  let u := readHead s c xs
  ⟨c,u.1,u.2⟩

def elapsed (s : State) (c : Board) (xs : List Point) : Nat :=
  (reading s (frame s c xs) xs).toNat

def localReading (s : State) (c : Board) (xs : List Point) (p : Point) : Nat :=
  ((bill (needle s p) s.board c xs + head p s - head p (frame s c xs)) % 4).toNat

theorem frame_run (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    frame s (run s n).board xs = run s n := by
  unfold frame
  rw [readHead_run s n hd hc]

theorem elapsed_run (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    elapsed s (run s n).board xs = n%16 := by
  unfold elapsed
  rw [frame_run s n hd hc,← recovered_sixteen s n hd hc]
  omega

theorem local_read_run (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) (p : Point) :
    localReading s (run s n).board xs p = (visitTimes s p n).length%4 := by
  unfold localReading
  rw [frame_run s n hd hc,← recovered s p n hd (records_of_covers hc)]
  omega

private theorem delta_visits (s : State) (n : Nat) (p : Point) :
    (visitTimes s p (n+1)).length = (visitTimes s p n).length +
      (if (run s n).pos = p then 1 else 0) := by
  by_cases hp : (run s n).pos = p <;> simp [visitTimes,List.range_succ,hp]

private theorem increment (s : State) (n : Nat) {ys : List Point} (hy : ys.Nodup) :
    (ys.map (fun p => (visitTimes s p (n+1)).length)).sum ≤
      (ys.map (fun p => (visitTimes s p n).length)).sum + 1 := by
  induction ys with
  | nil => simp
  | cons q ys ih =>
    obtain ⟨hq,hd⟩ := List.nodup_cons.mp hy
    simp only [List.map_cons,List.sum_cons,delta_visits s n q]
    by_cases he : (run s n).pos = q
    · have hh : ys.map (fun p => (visitTimes s p (n+1)).length) =
          ys.map (fun p => (visitTimes s p n).length) := by
        apply List.map_congr_left
        intro p hp
        have hn : q ≠ p := fun h => hq (h.symm ▸ hp)
        simp [delta_visits,he,hn]
      rw [hh]
      split <;> omega
    · have := ih hd
      rw [ite_eq_right he]
      omega

theorem probe_bound (s : State) (n : Nat) {ys : List Point} (hy : ys.Nodup) :
    (ys.map (fun p => (visitTimes s p n).length)).sum ≤ n := by
  induction n with
  | zero =>
    induction ys with
    | nil => exact Nat.le_refl _
    | cons p ys ih =>
      have := ih (List.nodup_cons.mp hy).2
      simpa [visitTimes] using this
  | succ n ih =>
    have := increment s n hy
    omega

/-- Any duplicate-free probe list, not necessarily a subset of the changes. -/
def debt (s : State) (c : Board) (xs ys : List Point) : Nat :=
  (ys.map (localReading s c xs)).sum

def lowerTime (s : State) (c : Board) (xs ys : List Point) : Nat :=
  let k := debt s c xs ys
  k + ((elapsed s c xs + 16 - k%16)%16)

theorem debt_bound (s : State) (n : Nat) {xs ys : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) (hy : ys.Nodup) :
    debt s (run s n).board xs ys ≤ n := by
  apply Nat.le_trans _ (probe_bound s n hy)
  unfold debt
  clear hy
  induction ys with
  | nil => exact Nat.le_refl _
  | cons p ys ih =>
    simp only [List.map_cons,List.sum_cons,local_read_run s n hd hc p]
    exact Nat.add_le_add (Nat.mod_le _ _) ih

/-- Round the sum of forced local times up to the correct time class. -/
theorem lowerTime_run (s : State) (n : Nat) {xs ys : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) (hy : ys.Nodup) :
    lowerTime s (run s n).board xs ys ≤ n ∧
    lowerTime s (run s n).board xs ys % 16 = n % 16 := by
  have := debt_bound s n hd hc hy
  unfold lowerTime
  rw [elapsed_run s n hd hc]
  dsimp only
  omega

end LangtonsAnt.ReadClock
