/-
  Round63.lean -- Round 63 kernel contribution.

  Main new theorem: every closed non-backtracking walk window in an
  irreflexive undirected graph contains a simple cycle window.  This is the
  window/interval version of "closed walk contains a simple cycle" that Round
  62 listed as the remaining graph-theoretic gap.

  The theorem is deliberately stated for an arbitrary `p : Nat -> V` and an
  arbitrary graph `G`; it therefore applies to real Langton trajectory
  windows, and to the concatenation of two return paths once that
  concatenation has been encoded as a function on `Nat`.
-/
import LangtonsAnt
import Round62

namespace LangtonsAnt.Round63

open LangtonsAnt
open LangtonsAnt.Round62

/-- `G` is symmetric (undirected). -/
def Symmetric {V : Type} (G : V → V → Prop) : Prop :=
  ∀ x y, G x y → G y x

/-- The edges of the interval `[a, a+L]` all lie in `G`. -/
def EdgeOn {V : Type} (G : V → V → Prop) (p : Nat → V) (a L : Nat) : Prop :=
  ∀ i, i < L → G (p (a + i)) (p (a + i + 1))

/-- `[a, a+L]` is a closed walk window. -/
def ClosedWindow {V : Type} (p : Nat → V) (a L : Nat) : Prop :=
  0 < L ∧ p (a + L) = p a

/-- A simple cycle window: length at least three, closed, every edge in `G`,
and no repeated vertex except the closing endpoint. -/
def IsSimpleCycleWindow {V : Type} (G : V → V → Prop) (p : Nat → V)
    (a L : Nat) : Prop :=
  3 ≤ L ∧ p (a + L) = p a ∧ EdgeOn G p a L ∧
    (∀ i, 0 < i → i < L → p (a + i) ≠ p a) ∧
    (∀ i j, 0 < i → i < j → j < L → p (a + i) ≠ p (a + j))

/-- Minimal positive closed-window length among all closed windows inside
`[A, B]`.  Pure well-ordering on `Nat`. -/
theorem exists_minimal_closed_length {V : Type} (p : Nat → V) (A B : Nat)
    (hex : ∃ a L, A ≤ a ∧ a + L ≤ B ∧ ClosedWindow p a L) :
    ∃ L, (∃ a, A ≤ a ∧ a + L ≤ B ∧ ClosedWindow p a L) ∧
      ∀ L', L' < L → ¬ ∃ a, A ≤ a ∧ a + L' ≤ B ∧ ClosedWindow p a L' := by
  let P : Nat → Prop := fun L => ∃ a, A ≤ a ∧ a + L ≤ B ∧ ClosedWindow p a L
  have key : ∀ n, P n → ∃ L, P L ∧ ∀ L', L' < L → ¬ P L' := by
    intro n hPn
    revert hPn
    apply Nat.strongRecOn (motive := fun k => P k → ∃ L, P L ∧ ∀ L', L' < L → ¬ P L') n
    intro n ih hPn
    by_cases hsmall : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hPm⟩ := hsmall
      exact ih m hmn hPm
    · exact ⟨n, hPn, fun m hmn hPm => hsmall ⟨m, hmn, hPm⟩⟩
  obtain ⟨a0, L0, h0⟩ := hex
  exact key L0 ⟨a0, h0⟩

/-- **Closed non-backtracking walk contains a simple cycle** (window form).

`hnb` says there is no immediate reversal `x-y-x` inside the window.  Without
this hypothesis the statement is false: a closed walk in a tree is a pure
backtracking walk and contains no simple cycle. -/
theorem exists_simple_cycle_window {V : Type} (G : V → V → Prop)
    (p : Nat → V) (A B : Nat)
    (hEdge : ∀ n, A ≤ n → n < B → G (p n) (p (n + 1)))
    (hirr : ∀ x, ¬ G x x)
    (hclosed : ∃ a L, A ≤ a ∧ a + L ≤ B ∧ ClosedWindow p a L)
    (hnb : ∀ a L, A ≤ a → a + L ≤ B → ClosedWindow p a L →
      ∀ i, i + 2 ≤ L → p (a + i) ≠ p (a + i + 2)) :
    ∃ a L, A ≤ a ∧ a + L ≤ B ∧ IsSimpleCycleWindow G p a L := by
  obtain ⟨L, ⟨a, haA, haB, hLpos, hLa⟩, hmin⟩ :=
    exists_minimal_closed_length p A B hclosed
  have hL3 : 3 ≤ L := by
    have hLne1 : L ≠ 1 := by
      intro hL1
      have hedge : G (p a) (p (a + 1)) := hEdge a haA (by omega)
      have heq : p (a + 1) = p a := by simpa [hL1] using hLa
      exact hirr (p a) (by simpa [heq] using hedge)
    have hLne2 : L ≠ 2 := by
      intro hL2
      have hbad := hnb a L haA haB ⟨hLpos, hLa⟩ 0 (by omega)
      have heq : p (a + 0) = p (a + 2) := by simpa [hL2] using hLa.symm
      exact hbad heq
    omega
  have hno0 : ∀ i, 0 < i → i < L → p (a + i) ≠ p a := by
    intro i hi0 hiL heq
    have hsub : ∃ a', A ≤ a' ∧ a' + (L - i) ≤ B ∧ ClosedWindow p a' (L - i) := by
      refine ⟨a + i, by omega, by omega, by omega, ?_⟩
      have hidx : a + i + (L - i) = a + L := by omega
      have hEq : p (a + i + (L - i)) = p (a + i) := by
        rw [hidx, hLa]
        exact heq.symm
      exact hEq
    have hlt : L - i < L := by omega
    exact hmin (L - i) hlt hsub
  have hnoij : ∀ i j, 0 < i → i < j → j < L → p (a + i) ≠ p (a + j) := by
    intro i j hi0 hij hjL heq
    have hsub : ∃ a', A ≤ a' ∧ a' + (j - i) ≤ B ∧ ClosedWindow p a' (j - i) := by
      refine ⟨a + i, by omega, by omega, by omega, ?_⟩
      have hidx : a + i + (j - i) = a + j := by omega
      have hEq : p (a + i + (j - i)) = p (a + i) := by
        rw [hidx]
        exact heq.symm
      exact hEq
    have hlt : j - i < L := by omega
    exact hmin (j - i) hlt hsub
  have hEdges : EdgeOn G p a L := by
    intro i hiL
    exact hEdge (a + i) (by omega) (by omega)
  exact ⟨a, L, haA, haB, hL3, hLa, hEdges, hno0, hnoij⟩

/-- Graph-level form of the "unique cycle through `α`" hypothesis: if every
simple cycle window uses the directed edge `alphaSrc -> alphaTgt`, then there
is no closed **non-backtracking** window all of whose edges avoid that arc.

This is the precise statement that Round 62's `ReturnStructure` step needs.
The no-backtracking hypothesis is essential: a closed walk in a tree can avoid
`α` and still be closed, but it is pure backtracking and has no simple cycle.
-/
theorem no_alpha_free_nonbacktracking {V : Type} (G : V → V → Prop)
    (p : Nat → V) (A B : Nat) (alphaSrc alphaTgt : V)
    (hEdge : ∀ n, A ≤ n → n < B → G (p n) (p (n + 1)))
    (hirr : ∀ x, ¬ G x x)
    (hUnique : ∀ a L, A ≤ a → a + L ≤ B →
      IsSimpleCycleWindow G p a L →
      ∃ i, i < L ∧ p (a + i) = alphaSrc ∧ p (a + i + 1) = alphaTgt)
    (hclosed : ∃ a L, A ≤ a ∧ a + L ≤ B ∧ ClosedWindow p a L)
    (hnb : ∀ a L, A ≤ a → a + L ≤ B → ClosedWindow p a L →
      ∀ i, i + 2 ≤ L → p (a + i) ≠ p (a + i + 2))
    (havoid : ∀ t, A ≤ t → t < B →
      ¬ (p t = alphaSrc ∧ p (t + 1) = alphaTgt)) : False := by
  obtain ⟨a, L, haA, haB, hcyc⟩ :=
    exists_simple_cycle_window G p A B hEdge hirr hclosed hnb
  obtain ⟨i, hiL, hsrc, htgt⟩ := hUnique a L haA haB hcyc
  have htA : A ≤ a + i := by omega
  have htB : a + i < B := by omega
  exact havoid (a + i) htA htB ⟨hsrc, htgt⟩

/-! ## Instantiation to a real Langton trajectory -/

/-- Undirected edge set actually traced by the first steps of a trajectory. -/
def usedEdge (s : State) (x y : Point) : Prop :=
  (∃ n, x = (run s n).pos ∧ y = (run s (n + 1)).pos) ∨
  (∃ n, y = (run s n).pos ∧ x = (run s (n + 1)).pos)

theorem usedEdge_symm (s : State) : Symmetric (usedEdge s) := by
  intro x y h
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem move_ne_self (p : Point) (d : Direction) : move p d ≠ p := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp [move] <;> omega

theorem usedEdge_irrefl (s : State) : ∀ x, ¬ usedEdge s x x := by
  intro x h
  rcases h with ⟨n, hx, hy⟩ | ⟨n, hx, hy⟩
  · have hpos : (run s (n + 1)).pos = (run s n).pos := by rw [← hy, ← hx]
    have hstep : (run s (n + 1)).pos =
        move (run s n).pos
          (turn ((run s n).board (run s n).pos) (run s n).dir) := rfl
    exact move_ne_self (run s n).pos _ (hstep.symm.trans hpos)
  · have hpos : (run s (n + 1)).pos = (run s n).pos := by rw [← hy, ← hx]
    have hstep : (run s (n + 1)).pos =
        move (run s n).pos
          (turn ((run s n).board (run s n).pos) (run s n).dir) := rfl
    exact move_ne_self (run s n).pos _ (hstep.symm.trans hpos)

/-- Every step of a trajectory is an edge of its used graph. -/
theorem trajectory_usedEdge (s : State) (n : Nat) :
    usedEdge s ((run s n).pos) ((run s (n + 1)).pos) :=
  Or.inl ⟨n, rfl, rfl⟩

/-- Concrete trajectory form of the cycle-extraction theorem. -/
theorem trajectory_closed_nonbacktracking_has_cycle (s : State) (N a L : Nat)
    (hwithin : a + L ≤ N)
    (hclosed : ClosedWindow (fun n => (run s n).pos) a L)
    (hnb : ∀ a' L', a' + L' ≤ N → ClosedWindow (fun n => (run s n).pos) a' L' →
      ∀ i, i + 2 ≤ L' → (run s (a' + i)).pos ≠ (run s (a' + i + 2)).pos) :
    ∃ a' L', a' + L' ≤ N ∧
      IsSimpleCycleWindow (usedEdge s) (fun n => (run s n).pos) a' L' := by
  have hEdge : ∀ n, 0 ≤ n → n < N →
      usedEdge s ((run s n).pos) ((run s (n + 1)).pos) := by
    intro n _ _
    exact trajectory_usedEdge s n
  have hclosed' : ∃ a' L', 0 ≤ a' ∧ a' + L' ≤ N ∧
      ClosedWindow (fun n => (run s n).pos) a' L' :=
    ⟨a, L, by omega, hwithin, hclosed⟩
  obtain ⟨a', L', _ha, hb, hcyc⟩ :=
    exists_simple_cycle_window (usedEdge s) (fun n => (run s n).pos) 0 N
      hEdge (usedEdge_irrefl s) hclosed' (by
        intro a' L' _ hle hcl i hi
        exact hnb a' L' hle hcl i hi)
  exact ⟨a', L', hb, hcyc⟩

end LangtonsAnt.Round63
