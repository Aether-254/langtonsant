import PassageBursts
import DiagonalHighwayReduction

/-!
# Strip capture from two independent local window tests

First, old directional records are surpassed with positive density over
some arbitrarily long windows. Second, across other arbitrarily late and
long windows the net change in one diagonal coordinate has arbitrarily
small average magnitude. The windows need not overlap. Their directions
may vary, and there is no bound on where the windows begin, or how far
the ant can stray inside them.
-/
namespace LangtonsAnt.FinitePassage
open DiagonalStrip

def transverse (s : State) (i n : Nat) : Nat :=
  (weight (run s (i+n)).pos - weight (run s i).pos).natAbs

/-- Rotation chooses one of x+y, y−x, −x−y, x−y. Only the two endpoints
are compared; there is no absolute bound on the diagonal coordinate. -/
def TransverseCancellation (s : State) : Prop :=
  ∀ D U : Nat, ∃ r : Direction, ∃ i n : Nat, U ≤ i ∧ U ≤ n ∧
    D * transverse (rotateState r s) i n ≤ n

private theorem weight_window (s : State) (i n : Nat) :
    -(n : Int) ≤ weight (run s (i+n)).pos - weight (run s i).pos ∧
    weight (run s (i+n)).pos - weight (run s i).pos ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : weight (run s (i+n)).pos - 1 ≤ weight (run s (i+n+1)).pos ∧
        weight (run s (i+n+1)).pos ≤ weight (run s (i+n)).pos + 1 := by
      change _ ≤ weight (move (run s (i+n)).pos (run s (i+n+1)).dir) ∧
        weight (move (run s (i+n)).pos (run s (i+n+1)).dir) ≤ _
      cases (run s (i+n+1)).dir <;> simp [move,weight] <;> omega
    rw [show i+n.succ = i+n+1 by omega]
    omega

/-- Nonzero transverse drift has a uniform positive average on every
sufficiently long tail interval, with a phase-independent error. -/
theorem transverse_lower {s : State} {T P : Nat} {v : Point} (hp : 0 < P)
    (hh : HighwayFrom s T P v) (hw : weight v ≠ 0) {i : Nat} (hi : T ≤ i) (n : Nat) :
    n ≤ P * transverse s i n + P * P + P := by
  let f := fun j => weight (run s j).pos
  have hstep (j : Nat) (hj : i ≤ j) : f (j+P) = f j + weight v := by
    unfold f
    rw [(hh _ (by omega)).1]
    unfold weight
    dsimp
    omega
  have hblocks (k : Nat) : (k : Int) ≤ f (i+P*k) - f i ∨
      (k : Int) ≤ f i - f (i+P*k) := by
    by_cases hsign : 0 < weight v
    · left
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hstep (i+P*k) (by omega)]
        omega
    · right
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hstep (i+P*k) (by omega)]
        omega
  let k := n/P
  let j := n%P
  have hj : j < P := Nat.mod_lt _ hp
  have he : P*k + j = n := Nat.div_add_mod _ _
  have he' : i+P*k+j = i+n := by omega
  have hwindow := weight_window s (i+P*k) j
  rw [he'] at hwindow
  have hk : k ≤ transverse s i n + P := by
    have hg := hblocks k
    unfold f at hg
    unfold transverse
    omega
  have hm := Nat.mul_le_mul_left P hk
  rw [Nat.mul_add] at hm
  omega

theorem diagonal_tail_of_cancellation {s : State} (hp : PeriodicTail s)
    (hc : TransverseCancellation s) : HasDiagonalTail s := by
  obtain ⟨T,P,v,hP,hh⟩ := hp
  let U := T + 2*(P*P+P) + 1
  obtain ⟨r,i,n,hi,hn,hsmall⟩ := hc (2*P) U
  have h' := hh.rotate r
  have hw : weight (rotatePoint r v) = 0 := by
    apply Classical.byContradiction
    intro hw
    have hu : T ≤ i := by dsimp [U] at hi; omega
    have hb := transverse_lower hP h' hw hu n
    rw [Nat.mul_assoc] at hsmall
    dsimp [U] at hn
    omega
  have hv := h'.drift_ne_zero hP
  let m := (rotatePoint r v).1
  have hdiag : rotatePoint r v = (m,-m) := by
    unfold weight at hw
    apply Prod.ext
    · rfl
    · change (rotatePoint r v).2 = -(rotatePoint r v).1
      omega
  have hm : m ≠ 0 := by
    intro h
    exact hv (by rw [hdiag,h]; simp)
  rw [hdiag] at h'
  exact ⟨r,T,P,m,hP,hm,h',fun j => h'.reads_periodic (by omega)⟩

theorem cancellation_of_diagonal_tail {s : State} (h : HasDiagonalTail s) :
    TransverseCancellation s := by
  obtain ⟨r,T,P,m,hP,_,hh,_⟩ := h
  intro D U
  let i := T+U
  have hzero (k : Nat) : weight (run (rotateState r s) (i+P*k)).pos =
      weight (run (rotateState r s) i).pos := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, (hh (i+P*k) (by dsimp [i]; omega)).1]
      unfold weight at *
      dsimp
      omega
  refine ⟨r,i,P*U,by dsimp [i]; omega,Nat.le_mul_of_pos_left _ hP,?_⟩
  simp [transverse,hzero]

theorem strip_iff_bursts_and_cancellation {s : State} (hf : FiniteSupport s.board) :
    EventuallyInDiagonalStrip s ↔ RecordBursts s ∧ TransverseCancellation s := by
  rw [oriented_strip_iff_diagonal_tail s hf]
  constructor
  · intro h
    refine ⟨(bursts_iff_periodic hf).2 ?_, cancellation_of_diagonal_tail h⟩
    obtain ⟨r,T,P,m,hP,_,hh,_⟩ := h
    exact periodic_unrotate (r := r) ⟨T,P,(m,-m),hP,hh⟩
  · exact fun h => diagonal_tail_of_cancellation ((bursts_iff_periodic hf).1 h.1) h.2

/-- A nonperiodic orbit cannot collapse the two new observations into a
strip, because it lacks the first observation. No unconditional proof of
either observation is asserted. -/
theorem highway_iff_window_tests_and_diagonal_classification :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → RecordBursts s ∧ TransverseCancellation s) ∧
      DiagonalTailsAreStandard := by
  rw [highway_iff_strip_capture_and_diagonal_classification]
  constructor
  · exact fun h => ⟨fun s hf => (strip_iff_bursts_and_cancellation hf).1 (h.1 s hf),h.2⟩
  · exact fun h => ⟨fun s hf => (strip_iff_bursts_and_cancellation hf).2 (h.1 s hf),h.2⟩

#print axioms transverse_lower
#print axioms diagonal_tail_of_cancellation
#print axioms cancellation_of_diagonal_tail
#print axioms strip_iff_bursts_and_cancellation
#print axioms highway_iff_window_tests_and_diagonal_classification
end LangtonsAnt.FinitePassage

