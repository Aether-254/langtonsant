import LShapedSpiralTData
import HighwayCounterexample
/-
A finite start whose spiral has a T-shaped outline, with two concave corners, for ever.

The start (`cells`, 855 black squares) gives on lap `k = 0, 1, 2, ...` exactly the turns `lap k`
(see `LShapedSpiralTData`): four growing walls, and two notches `V C V` of constant size.
Main results: `all_laps`, `turns`, `never_periodic`, `no_highway`.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace LSpiral.T
open Langton

/-! ## The finite checks -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = 855 ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap (10 + 2 * m) ++ lap (10 + 2 * m + 1) := by
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, lap, List.append_assoc, List.append_nil]
  rw [halves (show 13 + m + (2 + m) = 5 + (10 + 2 * m) by omega),
    halves (show 19 + m + (2 + m) = 11 + (10 + 2 * m) by omega),
    halves (show 8 + m + (3 + m) = 1 + (10 + 2 * m) by omega),
    halves (show 5 + m + (6 + m) = 1 + (10 + 2 * m) by omega),
    halves (show 13 + m + (3 + m) = 5 + (10 + 2 * m + 1) by omega),
    halves (show 19 + m + (3 + m) = 11 + (10 + 2 * m + 1) by omega),
    halves (show 9 + m + (3 + m) = 1 + (10 + 2 * m + 1) by omega),
    halves (show 6 + m + (6 + m) = 1 + (10 + 2 * m + 1) by omega)]

theorem leg0 : simW shape (laps lap 0 3) B0 27776 0 0 (isAt' B3 29318 0) = true := by decide +kernel
theorem leg3 : simW shape (laps lap 3 2) B3 29318 0 0 (isAt' B5 30346 0) = true := by decide +kernel
theorem leg5 : simW shape (laps lap 5 2) B5 30346 0 0 (isAt' B7 31374 0) = true := by decide +kernel
theorem leg7 : simW shape (laps lap 7 2) B7 31374 0 0 (isAt' B9 32402 0) = true := by decide +kernel
theorem leg9 : simW shape (laps lap 9 1) B9 32402 0 0 (isAt' B10 32916 0) = true := by decide +kernel
theorem leg10 : simW shape (laps lap 10 2) B10 32916 0 0 (isAtV B12 33944 0 vis) = true := by decide +kernel
theorem col0 : chkC shape B10 B12 vis (33 * 0) 33 = true := by decide +kernel
theorem col1 : chkC shape B10 B12 vis (33 * 1) 33 = true := by decide +kernel
theorem col2 : chkC shape B10 B12 vis (33 * 2) 33 = true := by decide +kernel
theorem col3 : chkC shape B10 B12 vis (33 * 3) 33 = true := by decide +kernel
theorem col4 : chkC shape B10 B12 vis (33 * 4) 33 = true := by decide +kernel
theorem col5 : chkC shape B10 B12 vis (33 * 5) 33 = true := by decide +kernel
theorem col6 : chkC shape B10 B12 vis (33 * 6) 33 = true := by decide +kernel
theorem col7 : chkC shape B10 B12 vis (33 * 7) 33 = true := by decide +kernel
theorem cols : ∀ i, i < 8 → chkC shape B10 B12 vis (33 * i) 33 = true
  | 0, _ => col0
  | 1, _ => col1
  | 2, _ => col2
  | 3, _ => col3
  | 4, _ => col4
  | 5, _ => col5
  | 6, _ => col6
  | 7, _ => col7
  | n + 8, h => absurd h (by omega)
theorem before : Go shape (laps lap 0 10) B0 27776 0 B10 32916 0 := by
  rw [show 10 = 3 + (2 + (2 + (2 + (1)))) from rfl, laps_add, laps_add, laps_add, laps_add]
  exact ((Go.of_sim leg0).trans ((Go.of_sim leg3).trans ((Go.of_sim leg5).trans ((Go.of_sim leg7).trans (Go.of_sim leg9)))))

/-- the ant starts at (0, 0) facing north -/
def start : State := { black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }
theorem rel0 : Rel shape B0 27776 0 start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (Leg.of_sim leg10) cols k
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (t : Nat) : Bool := turnOf start t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t :=
  spiral_not_periodic all_laps 5 (K 4) (by decide +kernel) (fun _ => ⟨_, rfl⟩) P hP

/-! ## The outline -/
/-- the corners `K 3`, `K 4` turn the heading to the left, the corner `C` turns it to the right -/
theorem turns : ((fin (K 3) 0 0 0 1).2.2 = (-1, 0) ∧ (fin (K 4) 0 0 0 1).2.2 = (-1, 0) ∧ (fin C 0 0 0 1).2.2 = (1, 0)) := by
  decide +kernel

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
end LSpiral.T
