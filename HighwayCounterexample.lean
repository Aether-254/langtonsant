import LangtonsAnt
import TwelveSquareSpiral

/-!
The highway conjecture is false.

`TwelveSquareSpiral` (Peiyuan Cai, adapting offroad-ant) proves that the turns of the ant
never become periodic from one start with 12 black squares. This file carries that result over
to the model of `LangtonsAnt` and refutes `HighwayConjecture` and `Period104Conjecture`.
The first finite counterexample, with 741 black squares, is due to Benjamin Gundersen.

Pure kernel proof: no `sorry`, no added axiom, no `native_decide`.
-/

namespace LangtonsAnt

/-- The unit vector of a heading. -/
def Direction.vector : Direction -> Int × Int
  | .north => (0, 1)
  | .east => (1, 0)
  | .south => (0, -1)
  | .west => (-1, 0)

/-- The 12 black squares, with the ant at the origin facing north. -/
def twelveSquares : State :=
  { board := fun p => Langton.cells.contains p, pos := (0, 0), dir := .north }

theorem twelveSquares_finiteSupport : FiniteSupport twelveSquares.board :=
  ⟨Langton.cells, fun _ h => List.contains_iff_mem.mp h⟩

/-- The same configuration in the two models. -/
structure SameState (s : State) (t : Langton.State) : Prop where
  board : ∀ a c, s.board (a, c) = t.black a c
  pos : s.pos = (t.x, t.y)
  dir : s.dir.vector = (t.dx, t.dy)

theorem SameState.read {s : State} {t : Langton.State} (h : SameState s t) :
    s.board s.pos = t.black t.x t.y := by
  rw [h.pos, h.board]

theorem SameState.step {s : State} {t : Langton.State} (h : SameState s t) :
    SameState (step s) (Langton.step t) := by
  have hread := h.read
  obtain ⟨board, pos, dir⟩ := s
  obtain ⟨black, x, y, dx, dy⟩ := t
  obtain ⟨hb, hp, hd⟩ := h
  simp only at hb hp hd hread
  subst hp
  constructor
  · intro a c
    simp only [LangtonsAnt.step, Langton.step, flip, Prod.mk.injEq]
    by_cases hz : a = x ∧ c = y
    · obtain ⟨rfl, rfl⟩ := hz
      simp [hb]
    · simp [hz, hb]
  · cases dir <;> cases hc : black x y <;>
      simp_all [LangtonsAnt.step, Langton.step, turn, move, Direction.left, Direction.right,
        Direction.vector] <;> omega
  · cases dir <;> cases hc : black x y <;>
      simp_all [LangtonsAnt.step, Langton.step, turn, Direction.left, Direction.right,
        Direction.vector] <;> omega

theorem run_step (s : State) (n : Nat) : run (step s) n = run s (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, ← run_succ]

theorem SameState.run (n : Nat) : ∀ {s : State} {t : Langton.State}, SameState s t ->
    SameState (run s n) (Langton.run n t) := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro s t h
    rw [← run_step]
    exact ih h.step

theorem twelveSquares_same : SameState twelveSquares Langton.start :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

/-- The color read here at time `n` is the turn recorded in `TwelveSquareSpiral`. -/
theorem twelveSquares_read (n : Nat) : readColor twelveSquares n = Langton.turn n :=
  (twelveSquares_same.run n).read

theorem twelveSquares_reads_never_periodic {P : Nat} (hP : 0 < P) :
    ¬ ∃ T, ∀ n, T ≤ n -> readColor twelveSquares (n + P) = readColor twelveSquares n := by
  simpa only [twelveSquares_read] using Langton.never_periodic P hP

theorem turn_injective {b c : Bool} {d : Direction} (h : turn b d = turn c d) : b = c := by
  revert h
  cases b <;> cases c <;> cases d <;> decide

/-- Repeating headings force repeating reads. -/
theorem HighwayFrom.read_periodic {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) {n : Nat} (hn : T ≤ n) :
    readColor s (n + P) = readColor s n := by
  have h0 := (h n hn).2
  have h1 := (h (n + 1) (by omega)).2
  rw [show n + 1 + P = n + P + 1 by omega, run_succ, run_succ] at h1
  simp only [step, h0] at h1
  exact turn_injective h1

/-- From the 12 squares the ant never enters a highway of any positive period or any drift. -/
theorem twelveSquares_no_highway {T P : Nat} {v : Point} (hP : 0 < P) :
    ¬ HighwayFrom twelveSquares T P v :=
  fun h => twelveSquares_reads_never_periodic hP ⟨T, fun _ hn => h.read_periodic hn⟩

theorem not_period104Conjecture : ¬ Period104Conjecture := by
  intro h
  obtain ⟨T, v, _, hw⟩ := h twelveSquares twelveSquares_finiteSupport
  exact twelveSquares_no_highway (by decide) hw

/-- The highway conjecture is false. -/
theorem not_highwayConjecture : ¬ HighwayConjecture :=
  fun h => not_period104Conjecture (highwayConjecture_implies_period104 h)

end LangtonsAnt
