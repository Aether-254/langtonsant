import LShapedSpiralData
import HighwayCounterexample
/-
A finite start whose spiral has an L-shaped outline, with one concave corner, for ever.

The start (`cells`, 703 black squares, `boards/B27.txt`) gives on lap `k = 0, 1, 2, ...` exactly the turns

  lap k = V^(1+k) K3  V^(8+k) K4  V^(4+k) K3  V^(1+k) K3  V^2 C V^2 K3.

`K3`, `K4` are convex corners (left turns), `C` is the 27-step concave corner (a right turn).
Four walls grow by one `V` per lap; the two walls of the notch always have the length `V^2`.
Main results: `all_laps`, `outline`, `never_periodic`, `no_highway`.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace LSpiral.L27
open Langton

/-! ## The finite checks -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = 703 ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap (10 + 2 * m) ++ lap (10 + 2 * m + 1) := by
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, lap, List.append_assoc, List.append_nil]
  rw [halves (show 9 + m + (2 + m) = 1 + (10 + 2 * m) by omega),
    halves (show 16 + m + (2 + m) = 8 + (10 + 2 * m) by omega),
    halves (show 7 + m + (7 + m) = 4 + (10 + 2 * m) by omega),
    halves (show 8 + m + (3 + m) = 1 + (10 + 2 * m) by omega),
    halves (show 9 + m + (3 + m) = 1 + (10 + 2 * m + 1) by omega),
    halves (show 16 + m + (3 + m) = 8 + (10 + 2 * m + 1) by omega),
    halves (show 7 + m + (8 + m) = 4 + (10 + 2 * m + 1) by omega),
    halves (show 9 + m + (3 + m) = 1 + (10 + 2 * m + 1) by omega)]

theorem leg0 : simW shape (laps lap 0 3) B0 25728 0 0 (isAt' B3 27270 0) = true := by decide +kernel
theorem leg3 : simW shape (laps lap 3 3) B3 27270 0 0 (isAt' B6 28812 0) = true := by decide +kernel
theorem leg6 : simW shape (laps lap 6 2) B6 28812 0 0 (isAt' B8 29840 0) = true := by decide +kernel
theorem leg8 : simW shape (laps lap 8 2) B8 29840 0 0 (isAt' B10 30868 0) = true := by decide +kernel
theorem leg10 : simW shape (laps lap 10 2) B10 30868 0 0 (isAtV B12 31896 0 vis) = true := by decide +kernel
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
theorem before : Go shape (laps lap 0 10) B0 25728 0 B10 30868 0 := by
  rw [show 10 = 3 + (3 + (2 + (2))) from rfl, laps_add, laps_add, laps_add]
  exact ((Go.of_sim leg0).trans ((Go.of_sim leg3).trans ((Go.of_sim leg6).trans (Go.of_sim leg8))))

/-- the ant starts at (0, 0) facing north -/
def start : State := { black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }
theorem rel0 : Rel shape B0 25728 0 start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (Leg.of_sim leg10) cols k
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (t : Nat) : Bool := turnOf start t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t :=
  spiral_not_periodic all_laps 1 (K 3) (by decide +kernel) (fun _ => ⟨_, rfl⟩) P hP

/-! ## The outline -/
theorem fin_reps (n : Nat) (x y ux uy hx hy : Int) (h : fin V 0 0 hx hy = (ux, uy, hx, hy)) :
    fin (reps n) x y hx hy = (x + n * ux, y + n * uy, hx, hy) := by
  refine (reps_ev ux uy hx hy (fun x y => ?_) n x y).2
  have := fin_shift V 0 0 hx hy x y
  simp only [Int.zero_add, h] at this
  rw [this, Int.add_comm x, Int.add_comm y]
theorem fin_word {w : List Bool} {hx hy a b hx' hy' : Int} (h : fin w 0 0 hx hy = (a, b, hx', hy')) (x y : Int) :
    fin w x y hx hy = (x + a, y + b, hx', hy') := by
  have := fin_shift w 0 0 hx hy x y
  simp only [Int.zero_add, h] at this
  rw [this, Int.add_comm x, Int.add_comm y]
/-- wall `V^n` and then a corner `w` -/
theorem fin_wall (n : Nat) (w : List Bool) {hx hy ux uy a b hx' hy' : Int} (hV : fin V 0 0 hx hy = (ux, uy, hx, hy))
    (hw : fin w 0 0 hx hy = (a, b, hx', hy')) (x y : Int) :
    fin (reps n ++ w) x y hx hy = (x + n * ux + a, y + n * uy + b, hx', hy') := by
  rw [fin_append, fin_reps n x y ux uy hx hy hV]; exact fin_word hw _ _
def pos (s : State) : Int × Int × Int × Int := (s.x, s.y, s.dx, s.dy)
theorem pos_run {w : List Bool} {s : State} (h : foll w s) {x y dx dy : Int} (hs : pos s = (x, y, dx, dy)) :
    pos (run w.length s) = fin w x y dx dy := by
  have := (good_of_foll _ _ h).2
  simp only [pos, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  exact this
theorem q4 {x y x' y' a b : Int} (h : x = x') (h' : y = y') : (x, y, a, b) = (x', y', a, b) := by rw [h, h']
def side1 (k : Nat) : List Bool := reps (1 + k) ++ K 3
def side2 (k : Nat) : List Bool := reps (8 + k) ++ K 4
def side3 (k : Nat) : List Bool := reps (4 + k) ++ K 3
def notch1 : List Bool := reps 2 ++ C
def notch2 : List Bool := reps 2 ++ K 3
theorem lap_sides (k : Nat) : lap k =
    side1 k ++ (side2 k ++ (side3 k ++ (side1 k ++ (notch1 ++ notch2)))) := by
  simp only [lap, side1, side2, side3, notch1, notch2, List.append_assoc]
theorem f1 (k : Nat) (x y : Int) : fin (side1 k) x y 0 1 = (x - 28 - 4 * k, y - 5, -1, 0) := by
  rw [side1, fin_wall (1 + k) (K 3) (ux := -4) (uy := 0) (a := -24) (b := -5) (hx' := -1) (hy' := 0)
    (by decide +kernel) (by decide +kernel)]
  exact q4 (by omega) (by omega)
theorem f2 (k : Nat) (x y : Int) : fin (side2 k) x y (-1) 0 = (x + 6, y - 61 - 4 * k, 0, -1) := by
  rw [side2, fin_wall (8 + k) (K 4) (ux := 0) (uy := -4) (a := 6) (b := -29) (hx' := 0) (hy' := -1)
    (by decide +kernel) (by decide +kernel)]
  exact q4 (by omega) (by omega)
theorem f3 (k : Nat) (x y : Int) : fin (side3 k) x y 0 (-1) = (x + 40 + 4 * k, y + 5, 1, 0) := by
  rw [side3, fin_wall (4 + k) (K 3) (ux := 4) (uy := 0) (a := 24) (b := 5) (hx' := 1) (hy' := 0)
    (by decide +kernel) (by decide +kernel)]
  exact q4 (by omega) (by omega)
theorem f4 (k : Nat) (x y : Int) : fin (side1 k) x y 1 0 = (x - 5, y + 28 + 4 * k, 0, 1) := by
  rw [side1, fin_wall (1 + k) (K 3) (ux := 0) (uy := 4) (a := -5) (b := 24) (hx' := 0) (hy' := 1)
    (by decide +kernel) (by decide +kernel)]
  exact q4 (by omega) (by omega)
theorem f5 (x y : Int) : fin notch1 x y 0 1 = (x - 6, y + 3, 1, 0) :=
  fin_word (a := -6) (b := 3) (by decide +kernel) x y
theorem f6 (x y : Int) : fin notch2 x y 1 0 = (x - 5, y + 32, 0, 1) :=
  fin_word (a := -5) (b := 32) (by decide +kernel) x y

/-- The outline on lap `k`: position and heading at the beginning of the six walls.
The ant runs west, south, east, north, west, north; the turn from the fifth wall to the sixth
is the only right turn.  The fifth and the sixth wall (the notch) have the same length on every lap,
and the notch moves out by (2, 2) per lap like the other corners. -/
theorem outline (k : Nat) :
    ∃ s1 s2 s3 s4 s5 : State, let s0 := run (time lap k) start
    pos s0 = (2 * (k : Int), 2 * (k : Int), 0, 1) ∧
    foll (side1 k) s0 ∧ s1 = run (side1 k).length s0 ∧ pos s1 = (-28 - 2 * (k : Int), 2 * (k : Int) - 5, -1, 0) ∧
    foll (side2 k) s1 ∧ s2 = run (side2 k).length s1 ∧ pos s2 = (-22 - 2 * (k : Int), -66 - 2 * (k : Int), 0, -1) ∧
    foll (side3 k) s2 ∧ s3 = run (side3 k).length s2 ∧ pos s3 = (18 + 2 * (k : Int), -61 - 2 * (k : Int), 1, 0) ∧
    foll (side1 k) s3 ∧ s4 = run (side1 k).length s3 ∧ pos s4 = (13 + 2 * (k : Int), 2 * (k : Int) - 33, 0, 1) ∧
    foll notch1 s4 ∧ s5 = run notch1.length s4 ∧ pos s5 = (7 + 2 * (k : Int), 2 * (k : Int) - 30, 1, 0) ∧
    foll notch2 s5 ∧ run notch2.length s5 = run (time lap (k + 1)) start := by
  have key : ∀ k : Nat, pos (run (time lap k) start) = (2 * (k : Int), 2 * (k : Int), 0, 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [time, run_add, pos_run (all_laps k) ih, lap_sides]
      simp only [fin_append, f1, f2, f3, f4, f5, f6]
      exact q4 (by omega) (by omega)
  have h0 := key k
  have hl := all_laps k
  rw [lap_sides] at hl
  obtain ⟨a1, hl⟩ := foll_split _ _ _ hl
  obtain ⟨a2, hl⟩ := foll_split _ _ _ hl
  obtain ⟨a3, hl⟩ := foll_split _ _ _ hl
  obtain ⟨a4, hl⟩ := foll_split _ _ _ hl
  obtain ⟨a5, a6⟩ := foll_split _ _ _ hl
  have b1 := (pos_run a1 h0).trans (f1 k _ _)
  have b2 := (pos_run a2 b1).trans (f2 k _ _)
  have b3 := (pos_run a3 b2).trans (f3 k _ _)
  have b4 := (pos_run a4 b3).trans (f4 k _ _)
  have b5 := (pos_run a5 b4).trans (f5 _ _)
  refine ⟨_, _, _, _, _, h0, a1, rfl, b1.trans ?_, a2, rfl, b2.trans ?_, a3, rfl, b3.trans ?_, a4, rfl, b4.trans ?_,
    a5, rfl, b5.trans ?_, a6, ?_⟩
  case refine_6 => rw [time, lap_sides]; simp only [List.length_append, run_add]
  all_goals exact q4 (by omega) (by omega)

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
end LSpiral.L27
