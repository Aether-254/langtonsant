import MovingJointFiniteData
import HighwayCounterexample
/-
A finite start with a joint that moves for ever.

From 564 black squares (`cells`), ant at the origin facing north, the turns on lap `k = 0, 1, 2, ...` are exactly

  lap k = V^(2 (k/2)) M V^6 K3   V^(1+k) K3   V^(5+k) K6   V^(1+k) K3,

`M = M0` (62 steps) for even `k`, `M = M1` (134 steps) for odd `k`: the moving joint of `MovingJoint`.
`K3`, `K6` are convex corners.  The joint stays six periods of `V` before the first corner, which moves out as fast
as the joint; the clean wall before the joint grows for ever.  The wall behind the joint is one row lower.
Main results: `all_laps`, `joint`, `joint_column`, `never_periodic`, `no_highway`.
The method (fold map, window, replay in the kernel) is that of `LShapedSpiralBase` and `TwelveSquareSpiral`.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace MovingJointFinite
open Langton LSpiral

/-! ## The finite checks (this part is written by `gen.py`) -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = 564 ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap (14 + 2 * m) ++ lap (14 + 2 * m + 1) := by
  have o0 : decide ((14 + 2 * m) % 2 = 1) = false := decide_eq_false (by omega)
  have o1 : decide ((14 + 2 * m + 1) % 2 = 1) = true := decide_eq_true (by omega)
  rw [lap, lap, o0, o1]
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, List.append_assoc, List.append_nil]
  rw [halves (show 12 + m + (2 + m) = 0 + 2 * ((14 + 2 * m) / 2) by omega),
    halves (show 13 + m + (2 + m) = 1 + (14 + 2 * m) by omega),
    halves (show 16 + m + (3 + m) = 5 + (14 + 2 * m) by omega),
    halves (show 6 + m + (9 + m) = 1 + (14 + 2 * m) by omega),
    halves (show 12 + m + (2 + m) = 0 + 2 * ((14 + 2 * m + 1) / 2) by omega),
    halves (show 13 + m + (3 + m) = 1 + (14 + 2 * m + 1) by omega),
    halves (show 16 + m + (4 + m) = 5 + (14 + 2 * m + 1) by omega),
    halves (show 7 + m + (9 + m) = 1 + (14 + 2 * m + 1) by omega)]

theorem leg0 : simW shape (laps lap 0 4) B0 19584 0 0 (isAt' B4 21640 0) = true := by decide +kernel
theorem leg4 : simW shape (laps lap 4 3) B4 21640 0 0 (isAt' B7 23182 0) = true := by decide +kernel
theorem leg7 : simW shape (laps lap 7 3) B7 23182 0 0 (isAt' B10 24724 0) = true := by decide +kernel
theorem leg10 : simW shape (laps lap 10 2) B10 24724 0 0 (isAt' B12 25752 0) = true := by decide +kernel
theorem leg12 : simW shape (laps lap 12 2) B12 25752 0 0 (isAt' B14 26780 0) = true := by decide +kernel
theorem leg14 : simW shape (laps lap 14 2) B14 26780 0 0 (isAtV B16 27808 0 vis) = true := by decide +kernel
theorem col0 : chkC shape B14 B16 vis (33 * 0) 33 = true := by decide +kernel
theorem col1 : chkC shape B14 B16 vis (33 * 1) 33 = true := by decide +kernel
theorem col2 : chkC shape B14 B16 vis (33 * 2) 33 = true := by decide +kernel
theorem col3 : chkC shape B14 B16 vis (33 * 3) 33 = true := by decide +kernel
theorem col4 : chkC shape B14 B16 vis (33 * 4) 33 = true := by decide +kernel
theorem col5 : chkC shape B14 B16 vis (33 * 5) 33 = true := by decide +kernel
theorem col6 : chkC shape B14 B16 vis (33 * 6) 33 = true := by decide +kernel
theorem col7 : chkC shape B14 B16 vis (33 * 7) 33 = true := by decide +kernel
theorem cols : ∀ i, i < 8 → chkC shape B14 B16 vis (33 * i) 33 = true
  | 0, _ => col0
  | 1, _ => col1
  | 2, _ => col2
  | 3, _ => col3
  | 4, _ => col4
  | 5, _ => col5
  | 6, _ => col6
  | 7, _ => col7
  | n + 8, h => absurd h (by omega)
theorem before : Go shape (laps lap 0 14) B0 19584 0 B14 26780 0 := by
  rw [show 14 = 4 + (3 + (3 + (2 + (2)))) from rfl, laps_add, laps_add, laps_add, laps_add]
  exact ((Go.of_sim leg0).trans ((Go.of_sim leg4).trans ((Go.of_sim leg7).trans ((Go.of_sim leg10).trans (Go.of_sim leg12)))))

/-- the ant starts at (0, 0) facing north -/
def start : State := { black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }
theorem rel0 : Rel shape B0 19584 0 start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (LSpiral.time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (LSpiral.Leg.of_sim leg14) cols k
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (t : Nat) : Bool := turnOf start t

/-! ## Where the joint is -/
def pos (s : State) : Int × Int × Int × Int := (s.x, s.y, s.dx, s.dy)
theorem q4 {x y x' y' a b : Int} (h : x = x') (h' : y = y') : (x, y, a, b) = (x', y', a, b) := by rw [h, h']
theorem pos_run {w : List Bool} {s : State} (h : foll w s) {x y dx dy : Int} (hs : pos s = (x, y, dx, dy)) :
    pos (run w.length s) = fin w x y dx dy := by
  have := (good_of_foll _ _ h).2
  simp only [pos, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  exact this
theorem fin_word {w : List Bool} {hx hy a b hx' hy' : Int} (h : fin w 0 0 hx hy = (a, b, hx', hy')) (x y : Int) :
    fin w x y hx hy = (x + a, y + b, hx', hy') := by
  have := fin_shift w 0 0 hx hy x y
  simp only [Int.zero_add, h] at this
  rw [this, Int.add_comm x, Int.add_comm y]
theorem fin_reps (n : Nat) {ux uy hx hy : Int} (h : fin V 0 0 hx hy = (ux, uy, hx, hy)) (x y : Int) :
    fin (reps n) x y hx hy = (x + n * ux, y + n * uy, hx, hy) :=
  (reps_ev ux uy hx hy (fun x y => (fin_word h x y).trans (q4 (by omega) (by omega))) n x y).2
theorem vN (n : Nat) (x y : Int) : fin (reps n) x y 0 1 = (x + n * (-4), y + n * 0, 0, 1) :=
  fin_reps n (by decide +kernel) x y
theorem vW (n : Nat) (x y : Int) : fin (reps n) x y (-1) 0 = (x + n * 0, y + n * (-4), -1, 0) :=
  fin_reps n (by decide +kernel) x y
theorem vS (n : Nat) (x y : Int) : fin (reps n) x y 0 (-1) = (x + n * 4, y + n * 0, 0, -1) :=
  fin_reps n (by decide +kernel) x y
theorem vE (n : Nat) (x y : Int) : fin (reps n) x y 1 0 = (x + n * 0, y + n * 4, 1, 0) :=
  fin_reps n (by decide +kernel) x y

/-- is lap `k` odd? -/
def od (k : Nat) : Bool := decide (k % 2 = 1)
theorem e2_od (k : Nat) : MovingJoint.e2 (od k) = 2 * ((k % 2 : Nat) : Int) := by
  unfold od MovingJoint.e2
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;> rfl
theorem fin_joint (e : Bool) (x y : Int) :
    fin (MovingJoint.Mj e) x y 0 1 = (x - 9 - 2 * MovingJoint.e2 e, y - 1, 0, 1) :=
  (fin_word (MovingJoint.finM e) x y).trans (q4 (by omega) (by omega))
/-- the three other walls -/
def tail (k : Nat) : List Bool := reps (1 + k) ++ (K 3 ++ (reps (5 + k) ++ (K 6 ++ (reps (1 + k) ++ K 3))))
theorem lap_eq (k : Nat) : lap k = reps (0 + 2 * (k / 2)) ++ (MovingJoint.Mj (od k) ++ (reps 6 ++ (K 3 ++ tail k))) := by
  simp only [lap, after, tail, od, List.append_assoc]
theorem fin_tail (k : Nat) (x y : Int) : fin (tail k) x y (-1) 0 = (x + 59 + 4 * k, y + 8, 0, 1) := by
  simp only [tail, fin_append]
  rw [vW, fin_word (w := K 3) (hx := -1) (hy := 0) (a := 5) (b := -24) (hx' := 0) (hy' := -1) (by decide +kernel),
    vS, fin_word (w := K 6) (hx := 0) (hy := -1) (a := 39) (b := 8) (hx' := 1) (hy' := 0) (by decide +kernel),
    vE, fin_word (w := K 3) (hx := 1) (hy := 0) (a := -5) (b := 24) (hx' := 0) (hy' := 1) (by decide +kernel)]
  exact q4 (by dsimp only; omega) (by dsimp only; omega)
theorem finK (x y : Int) : fin (K 3) x y 0 1 = (x - 24, y - 5, -1, 0) :=
  fin_word (a := -24) (b := -5) (by decide +kernel) x y
/-- lap `k` begins at `(2k, 2k)`, facing north -/
theorem lap_start : ∀ k : Nat, pos (run (LSpiral.time lap k) start) = (2 * (k : Int), 2 * (k : Int), 0, 1)
  | 0 => rfl
  | k + 1 => by
    have e := e2_od k
    rw [LSpiral.time, run_add, pos_run (all_laps k) (lap_start k), lap_eq]
    simp only [fin_append]
    rw [vN, fin_joint, vN, finK, fin_tail]
    exact q4 (by dsimp only; omega) (by dsimp only; omega)
/-- the time at which the joint begins on lap `k` -/
def jt (k : Nat) : Nat := LSpiral.time lap k + (reps (2 * (k / 2))).length
/-- the column in which the joint begins on lap `k` -/
def jc (k : Nat) : Int := 2 * ((k % 2 : Nat) : Int) - 4 * ((k / 2 : Nat) : Int)
/-- **The joint on lap `k`.**  The ant starts the lap at `(2k, 2k)`, runs along `2 (k/2)` clean periods of `V`,
and then makes the turns of the joint, from `(jc k, 2k)` to `(jc k - 9, 2k - 1)` (`k` even) or
`(jc k - 13, 2k - 1)` (`k` odd).  Behind the joint, one row lower, are six more periods and the corner. -/
theorem joint (k : Nat) :
    pos (run (LSpiral.time lap k) start) = (2 * (k : Int), 2 * (k : Int), 0, 1) ∧
    foll (reps (2 * (k / 2))) (run (LSpiral.time lap k) start) ∧
    pos (run (jt k) start) = (jc k, 2 * (k : Int), 0, 1) ∧
    foll (MovingJoint.Mj (od k)) (run (jt k) start) ∧
    pos (run (jt k + (MovingJoint.Mj (od k)).length) start)
      = (jc k - 9 - 4 * ((k % 2 : Nat) : Int), 2 * (k : Int) - 1, 0, 1) ∧
    foll (reps 6 ++ (K 3 ++ tail k)) (run (jt k + (MovingJoint.Mj (od k)).length) start) := by
  have h0 := lap_start k
  have hl := all_laps k
  rw [lap_eq, Nat.zero_add] at hl
  obtain ⟨a1, hl⟩ := foll_split _ _ _ hl
  obtain ⟨a2, a3⟩ := foll_split _ _ _ hl
  have b1 := (pos_run a1 h0).trans (vN _ _ _)
  have b2 := (pos_run a2 b1).trans (fin_joint _ _ _)
  have e := e2_od k
  simp only [← run_add] at a2 a3 b1 b2
  exact ⟨h0, a1, b1.trans (q4 (by simp only [jc]; omega) (by omega)), a2,
    b2.trans (q4 (by simp only [jc]; omega) (by omega)), a3⟩
theorem time_lt (k : Nat) : LSpiral.time lap k < LSpiral.time lap (k + 1) := by
  rw [LSpiral.time, lap_eq]
  have : (MovingJoint.Mj (od k)).length ≠ 0 := by cases od k <;> decide
  simp only [List.length_append]; omega
/-- **The joint moves for ever.**  In double lap `m = 0, 1, 2, ...` there are times `T m < T' m < T (m + 1)` such that the ant
makes the 62 turns `M0` starting at time `T m` from `(-4m, 4m)`, and the 134 turns `M1` starting at time `T' m`
from `(2 - 4m, 4m + 2)`, each time facing north: 4 squares to the west per double lap, without end. -/
theorem joint_column : ∃ T T' : Nat → Nat, ∀ m : Nat, (T m < T' m ∧ T' m < T (m + 1)) ∧
    pos (run (T m) start) = (-4 * (m : Int), 4 * (m : Int), 0, 1) ∧
    (∀ i (hi : i < MovingJoint.M0.length), turn (T m + i) = MovingJoint.M0[i]) ∧
    pos (run (T' m) start) = (2 - 4 * (m : Int), 4 * (m : Int) + 2, 0, 1) ∧
    (∀ i (hi : i < MovingJoint.M1.length), turn (T' m + i) = MovingJoint.M1[i]) := by
  refine ⟨fun m => jt (2 * m), fun m => jt (2 * m + 1), fun m => ?_⟩
  obtain ⟨-, -, a3, a4, -, -⟩ := joint (2 * m)
  obtain ⟨-, -, b3, b4, -, -⟩ := joint (2 * m + 1)
  have o0 : od (2 * m) = false := decide_eq_false (by omega)
  have o1 : od (2 * m + 1) = true := decide_eq_true (by omega)
  rw [o0] at a4; rw [o1] at b4
  refine ⟨?_, a3.trans (q4 (by simp only [jc]; omega) (by omega)), fun i hi => ?_,
    b3.trans (q4 (by simp only [jc]; omega) (by omega)), fun i hi => ?_⟩
  · have h1 : LSpiral.time lap (2 * m + 1) = LSpiral.time lap (2 * m) + (lap (2 * m)).length := rfl
    have h2 := time_lt (2 * m + 1)
    have h3 : (lap (2 * m)).length > (reps (2 * m)).length := by
      rw [lap_eq, o0, show 0 + 2 * (2 * m / 2) = 2 * m by omega]
      have : (MovingJoint.Mj false).length = 62 := rfl
      simp only [List.length_append]; omega
    have h4 : LSpiral.time lap (2 * m + 1 + 1) = LSpiral.time lap (2 * m + 1) + (lap (2 * m + 1)).length := rfl
    have h5 : (lap (2 * m + 1)).length > (reps (2 * m)).length := by
      rw [lap_eq, o1, show 0 + 2 * ((2 * m + 1) / 2) = 2 * m by omega]
      have : (MovingJoint.Mj true).length = 134 := rfl
      simp only [List.length_append]; omega
    simp only [jt, show 2 * (2 * m / 2) = 2 * m by omega, show 2 * ((2 * m + 1) / 2) = 2 * m by omega,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega, reps_length]
    simp only [reps_length] at h3 h5
    omega
  · have := Langton.foll_get _ _ a4 i hi
    rwa [← run_add] at this
  · have := Langton.foll_get _ _ b4 i hi
    rwa [← run_add] at this

/-! ## No highway -/
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t := by
  apply not_periodic turn MovingJoint.M1 (by decide) P hP
  intro N
  have o1 : od (2 * N + 1) = true := decide_eq_true (by omega)
  have ge : ∀ k, k ≤ LSpiral.time lap k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := time_lt k; omega
  have h : lap (2 * N + 1) = reps (2 * N) ++ (MovingJoint.M1 ++ (reps 6 ++ (K 3 ++ tail (2 * N + 1)))) := by
    rw [lap_eq, o1, show 0 + 2 * ((2 * N + 1) / 2) = 2 * N by omega]; rfl
  refine ⟨LSpiral.time lap (2 * N + 1), 2 * N, reps 6 ++ (K 3 ++ tail (2 * N + 1)), by have := ge (2 * N + 1); omega,
    by omega, ?_⟩
  rw [← h]; intro i hi
  have := Langton.foll_get _ _ (all_laps (2 * N + 1)) i hi
  rwa [← run_add] at this

/-! ## The same in the model of `LangtonsAnt` -/
/-- the same start: black squares `cells`, the ant at the origin facing north -/
def lStart : LangtonsAnt.State := { board := fun p => cells.contains p, pos := (0, 0), dir := .north }
theorem lStart_finite : LangtonsAnt.FiniteSupport lStart.board := ⟨cells, fun _ h => List.contains_iff_mem.mp h⟩
/-- From this start the ant never enters a highway of any positive period or any drift. -/
theorem no_highway {t P : Nat} {v : LangtonsAnt.Point} (hP : 0 < P) : ¬ LangtonsAnt.HighwayFrom lStart t P v := by
  intro h
  have hs : LangtonsAnt.SameState lStart start := ⟨fun _ _ => rfl, rfl, rfl⟩
  refine never_periodic P hP ⟨t, fun n hn => ?_⟩
  have := h.read_periodic hn
  simp only [LangtonsAnt.readColor] at this
  rw [(hs.run _).read, (hs.run _).read] at this
  exact this
end MovingJointFinite
