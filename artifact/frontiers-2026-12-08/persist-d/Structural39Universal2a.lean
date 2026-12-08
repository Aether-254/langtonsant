import Structural35A3B

set_option linter.unusedVariables false

namespace LangtonsAnt.Structural39Universal2a

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/- A uniform scalar potential at depth 2*a-b-1.  The stronger proposed
   2*a-1 graph bound fails on scaled odd q=1 examples, including (6,2).
   Only the horizontal displacement is needed for the contradiction. -/
def cap (a b : Int) : Int := 2 * a - b - 1

def S (a b : Int) (s : Int × Direction) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ cap a b ∧
  match s.2 with
  | .east => a ≤ s.1
  | .west => s.1 ≤ cap a b - a
  | .north => s.1 ≤ cap a b - a + b ∨ a + b ≤ s.1
  | .south => s.1 ≤ cap a b - a - b ∨ a - b ≤ s.1

def X (a b L : Int) : Direction → Int
  | .east => 0
  | .west => -1
  | .north => if a ≤ L then 0 else -1
  | .south => if a - b ≤ L then 0 else -1

theorem closure {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (h2 : 2 * b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ cap a b) :
    S a b (succPQ a b s c) := by
  rcases s with ⟨L, d⟩
  cases d <;> cases c <;>
    simp_all [S, succPQ, lamPQ, turn, Direction.left, Direction.right, cap] <;> omega

theorem recurrence {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (h2 : 2 * b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ cap a b) :
    X a b (succPQ a b s c).1 (succPQ a b s c).2 =
      X a b s.1 s.2 + (u34 (turn c s.2)).1 := by
  rcases s with ⟨L, d⟩
  cases d <;> cases c <;>
    simp_all [S, succPQ, lamPQ, turn, Direction.left, Direction.right, cap, X, u34] <;>
    (try split) <;> omega

theorem no_drift_of_depth {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat}
    (hb : 0 < b) (h2 : 2 * b < a)
    (hper : wordTrace w (n0 + P) =
      (addPoint (b, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a b (wordPos w n0) = M)
    (hmax : ∀ m, lvl a b (wordPos w m) ≤ M)
    (hmin : ∀ m, M - cap a b ≤ lvl a b (wordPos w m)) : False := by
  have hleg (n : Nat) :
      0 ≤ (sigmaPQ a b (cap a b) w M n0 n).1 ∧
      (sigmaPQ a b (cap a b) w M n0 n).1 ≤ cap a b := by
    have := hmin (n0 + n)
    have := hmax (n0 + n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, S a b (sigmaPQ a b (cap a b) w M n0 n) := by
    intro n
    induction n with
    | zero =>
      simp only [sigmaPQ, Nat.add_zero, hlev0, hdir0, S, cap]
      omega
    | succ n ih =>
      rw [sigmaPQ_succ]
      apply closure hb h2 ih
      rw [← sigmaPQ_succ]
      exact hleg (n + 1)
  have hstep (n : Nat) :
      X a b (sigmaPQ a b (cap a b) w M n0 (n+1)).1
        (sigmaPQ a b (cap a b) w M n0 (n+1)).2 =
      X a b (sigmaPQ a b (cap a b) w M n0 n).1
        (sigmaPQ a b (cap a b) w M n0 n).2 +
      ((wordPos w (n0+n+1)).1 - (wordPos w (n0+n)).1) := by
    have hr := recurrence (c := w (n0+n)) hb h2 (hmem n)
      (by rw [← sigmaPQ_succ]; exact hleg (n+1))
    rw [sigmaPQ_succ]
    rw [hr]
    have hp : wordPos w (n0+n+1) =
        move (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2) := rfl
    have hd := congrArg Prod.fst
      (subPoint_move_u (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2))
    simp only [subPoint] at hd
    simpa only [sigmaPQ, hp] using congrArg
      (fun z => X a b (sigmaPQ a b (cap a b) w M n0 n).1
        (sigmaPQ a b (cap a b) w M n0 n).2 + z) hd.symm
  have ht : ∀ n, X a b (sigmaPQ a b (cap a b) w M n0 n).1
      (sigmaPQ a b (cap a b) w M n0 n).2 =
      (wordPos w (n0+n)).1 - (wordPos w n0).1 := by
    intro n
    induction n with
    | zero => simp [sigmaPQ, hdir0, X]
    | succ n ih => rw [hstep, ih]; simp only [Nat.add_assoc]; omega
  have hp := congrArg (fun z : Point × Direction => z.1.1) hper
  have hd := congrArg (fun z : Point × Direction => z.2) hper
  have htP := ht P
  simp only [sigmaPQ, hd, hdir0, X] at htP
  simp only [addPoint] at hp
  change (wordPos w (n0 + P)).1 = b + (wordPos w n0).1 at hp
  omega

/-- Uniform bound, without any coprimality assumption. -/
theorem depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2 * b < a)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b, -a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    2 * a - b ≤ H := by
  by_cases hlt : H < 2 * a - b
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists hb (by omega) h hdrift hMex hmaxP
    have hmin : ∀ m, M - cap a b ≤ lvl a b (wordPos (repeatWord P w) m) := by
      intro m
      have := hH m
      unfold cap
      omega
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth hb h2 hper hdir0 hlev0 hmax hmin
  · omega

/-- Combine both universal bounds; improve strictly whenever a > 3*b. -/
theorem combined_depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2 * b < a)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b, -a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    max (a + 2*b) (2*a-b) ≤ H := by
  have h1 := Structural35A3B.oblique_drift_level_gap_caseII_unified
    hb h2 h hdrift hMex hmaxP hH
  have h2 := depth_bound hb h2 h hdrift hMex hmaxP hH
  omega

/-- A reachable six-edge cycle obstructs every point potential at depth >= 5*b.
    This is a graph obstruction, not a ConsistentWord counterexample. -/
theorem scaled_boundary_no_potential {b H : Int} (hb : 0 < b) (hH : 5*b ≤ H)
    (R : Int × Direction → Prop) (Phi : Int → Direction → Point)
    (hstart : R (H, .east))
    (hclosed : ∀ s c, R s →
      (0 ≤ (succPQ (3*b) b s c).1 ∧ (succPQ (3*b) b s c).1 ≤ H) →
      R (succPQ (3*b) b s c))
    (hrec : ∀ s c, R s →
      (0 ≤ (succPQ (3*b) b s c).1 ∧ (succPQ (3*b) b s c).1 ≤ H) →
      Phi (succPQ (3*b) b s c).1 (succPQ (3*b) b s c).2 =
        addPoint (Phi s.1 s.2) (u34 (turn c s.2))) : False := by
  have step (s : Int × Direction) (c : Bool) (hs : R s)
      (hl : 0 ≤ (succPQ (3*b) b s c).1 ∧ (succPQ (3*b) b s c).1 ≤ H) :=
    And.intro (hclosed s c hs hl) (congrArg Prod.fst (hrec s c hs hl))
  have h1 := step (H, .east) false hstart (by
    simp [succPQ, lamPQ, turn, Direction.right]; omega)
  simp only [succPQ, lamPQ, turn, Bool.false_eq_true, ite_false, Direction.right,
    u34, addPoint, Int.add_zero] at h1
  have h2 := step (H + -b, .south) false h1.1 (by
    simp [succPQ, lamPQ, turn, Direction.right]; omega)
  simp only [succPQ, lamPQ, turn, Bool.false_eq_true, ite_false, Direction.right,
    u34, addPoint, Int.add_zero] at h2
  have h3 := step (H + -b + -(3*b), .west) true h2.1 (by
    simp [succPQ, lamPQ, turn, Direction.left]; omega)
  simp only [succPQ, lamPQ, turn, ite_true, Direction.left,
    u34, addPoint, Int.add_zero] at h3
  have h4 := step (H + -b + -(3*b) + -b, .south) true h3.1 (by
    simp [succPQ, lamPQ, turn, Direction.left]; omega)
  simp only [succPQ, lamPQ, turn, ite_true, Direction.left,
    u34, addPoint, Int.add_zero] at h4
  have h5 := step (H + -b + -(3*b) + -b + 3*b, .east) false h4.1 (by
    simp [succPQ, lamPQ, turn, Direction.right]; omega)
  simp only [succPQ, lamPQ, turn, Bool.false_eq_true, ite_false, Direction.right,
    u34, addPoint, Int.add_zero] at h5
  have h6 := step (H + -b + -(3*b) + -b + 3*b + -b, .south) true h5.1 (by
    simp [succPQ, lamPQ, turn, Direction.left]; omega)
  simp only [succPQ, lamPQ, turn, ite_true, Direction.left,
    u34, addPoint, Int.add_zero] at h6
  have he : H + -b + -(3*b) + -b + 3*b + -b + 3*b = H := by omega
  rw [he] at h6
  omega

#print axioms scaled_boundary_no_potential
#print axioms no_drift_of_depth
#print axioms depth_bound
#print axioms combined_depth_bound

end LangtonsAnt.Structural39Universal2a
