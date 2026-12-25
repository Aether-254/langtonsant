import LShapedSpiralPlusData
import HighwayCounterexample
/-
A finite start whose spiral has the outline of a plus sign, with four concave corners, for ever.

The start (`cells`, 1025 black squares) gives on lap `k = 0, 1, 2, ...` exactly the turns `lap k`
(see `LShapedSpiralPlusData`): four growing walls, and four notches `V C V` of constant size.
Main results: `all_laps`, `turns`, `never_periodic`, `no_highway`.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace LSpiral.Plus
open Langton

/-! ## The finite checks -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = 1025 ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap (16 + 2 * m) ++ lap (16 + 2 * m + 1) := by
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, lap, List.append_assoc, List.append_nil]
  rw [halves (show 17 + m + (2 + m) = 3 + (16 + 2 * m) by omega),
    halves (show 15 + m + (2 + m) = 1 + (16 + 2 * m) by omega),
    halves (show 13 + m + (4 + m) = 1 + (16 + 2 * m) by omega),
    halves (show 13 + m + (4 + m) = 1 + (16 + 2 * m) by omega),
    halves (show 17 + m + (3 + m) = 3 + (16 + 2 * m + 1) by omega),
    halves (show 15 + m + (3 + m) = 1 + (16 + 2 * m + 1) by omega),
    halves (show 14 + m + (4 + m) = 1 + (16 + 2 * m + 1) by omega),
    halves (show 13 + m + (5 + m) = 1 + (16 + 2 * m + 1) by omega)]

theorem leg0 : simW shape (laps lap 0 2) B0 30080 0 0 (isAt' B2 31108 0) = true := by decide +kernel
theorem leg2 : simW shape (laps lap 2 2) B2 31108 0 0 (isAt' B4 32136 0) = true := by decide +kernel
theorem leg4 : simW shape (laps lap 4 2) B4 32136 0 0 (isAt' B6 33164 0) = true := by decide +kernel
theorem leg6 : simW shape (laps lap 6 2) B6 33164 0 0 (isAt' B8 34192 0) = true := by decide +kernel
theorem leg8 : simW shape (laps lap 8 2) B8 34192 0 0 (isAt' B10 35220 0) = true := by decide +kernel
theorem leg10 : simW shape (laps lap 10 2) B10 35220 0 0 (isAt' B12 36248 0) = true := by decide +kernel
theorem leg12 : simW shape (laps lap 12 1) B12 36248 0 0 (isAt' B13 36762 0) = true := by decide +kernel
theorem leg13 : simW shape (laps lap 13 1) B13 36762 0 0 (isAt' B14 37276 0) = true := by decide +kernel
theorem leg14 : simW shape (laps lap 14 1) B14 37276 0 0 (isAt' B15 37790 0) = true := by decide +kernel
theorem leg15 : simW shape (laps lap 15 1) B15 37790 0 0 (isAt' B16 38304 0) = true := by decide +kernel
theorem leg16 : simW shape (laps lap 16 2) B16 38304 0 0 (isAtV B18 39332 0 vis) = true := by decide +kernel
theorem col0 : chkC shape B16 B18 vis (33 * 0) 33 = true := by decide +kernel
theorem col1 : chkC shape B16 B18 vis (33 * 1) 33 = true := by decide +kernel
theorem col2 : chkC shape B16 B18 vis (33 * 2) 33 = true := by decide +kernel
theorem col3 : chkC shape B16 B18 vis (33 * 3) 33 = true := by decide +kernel
theorem col4 : chkC shape B16 B18 vis (33 * 4) 33 = true := by decide +kernel
theorem col5 : chkC shape B16 B18 vis (33 * 5) 33 = true := by decide +kernel
theorem col6 : chkC shape B16 B18 vis (33 * 6) 33 = true := by decide +kernel
theorem col7 : chkC shape B16 B18 vis (33 * 7) 33 = true := by decide +kernel
theorem cols : ∀ i, i < 8 → chkC shape B16 B18 vis (33 * i) 33 = true
  | 0, _ => col0
  | 1, _ => col1
  | 2, _ => col2
  | 3, _ => col3
  | 4, _ => col4
  | 5, _ => col5
  | 6, _ => col6
  | 7, _ => col7
  | n + 8, h => absurd h (by omega)
theorem before : Go shape (laps lap 0 16) B0 30080 0 B16 38304 0 := by
  rw [show 16 = 2 + (2 + (2 + (2 + (2 + (2 + (1 + (1 + (1 + (1))))))))) from rfl, laps_add, laps_add, laps_add, laps_add, laps_add, laps_add, laps_add, laps_add, laps_add]
  exact ((Go.of_sim leg0).trans ((Go.of_sim leg2).trans ((Go.of_sim leg4).trans ((Go.of_sim leg6).trans ((Go.of_sim leg8).trans ((Go.of_sim leg10).trans ((Go.of_sim leg12).trans ((Go.of_sim leg13).trans ((Go.of_sim leg14).trans (Go.of_sim leg15))))))))))

/-- the ant starts at (0, 0) facing north -/
def start : State := { black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }
theorem rel0 : Rel shape B0 30080 0 start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (Leg.of_sim leg16) cols k
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (t : Nat) : Bool := turnOf start t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t :=
  spiral_not_periodic all_laps 3 (K 3) (by decide +kernel) (fun _ => ⟨_, rfl⟩) P hP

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
end LSpiral.Plus
