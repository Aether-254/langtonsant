import PeakDepth

/-!
# A frequent site forces an excursion on every axial side

The n observations are T,...,T+n−1. Neither the initial state nor the
state at time T is restricted. In particular the statement is uniform
over starting times and even over sites that depend on the interval.
-/
namespace LangtonsAnt.Occupation
open DiagonalStrip

theorem rotated (s : State) (p : Point) (r : Direction) (n : Nat) :
    visitTimes (rotateState r s) (rotatePoint r p) n = visitTimes s p n := by
  unfold visitTimes
  have he : (fun t => decide ((run (rotateState r s) t).pos = rotatePoint r p)) =
      (fun t => decide ((run s t).pos = p)) := by
    funext t
    rw [rotate_run]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change rotatePoint r (run s t).pos = rotatePoint r p ↔ _
    constructor
    · intro h
      simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation r)) h
    · exact congrArg (rotatePoint r)
  rw [he]

def count (s : State) (T n : Nat) (p : Point) : Nat :=
  (visitTimes (run s T) p n).length

theorem parallel_power (s : State) (T n d A : Nat) (p : Point) (r : Direction)
    (h : ∀ q, (rotatePoint r q).2 = (rotatePoint r p).2+d → max 1 (count s T n q) ≤ A) :
    count s T n p ^ (2^d) ≤ (20*n)^(2^d-1)*A := by
  unfold count
  rw [← rotated (run s T) p r n]
  refine line_power (s := rotateState r (run s T)) d (rotatePoint r p).2 ?_
    (rotatePoint r p).1
  intro z
  let q := rotatePoint (inverseRotation r) (z,(rotatePoint r p).2+d)
  have he : rotatePoint r q = (z,(rotatePoint r p).2+d) := inverse_rotatePoint _ _
  have hh := h q (by rw [he])
  unfold count at hh
  rw [← rotated (run s T) q r n,he] at hh
  exact hh

theorem wall_power (s : State) (T n d : Nat) (p : Point) (r : Direction)
    (hw : ∀ i < n, (rotatePoint r (run s (T+i)).pos).2 < (rotatePoint r p).2+d) :
    count s T n p ^ (2^d) ≤ (20*n)^(2^d-1) := by
  unfold count
  rw [← rotated (run s T) p r n]
  refine depth_power (s := rotateState r (run s T)) d (rotatePoint r p).2 ?_
    (rotatePoint r p).1
  intro i hi
  rw [rotate_run,← run_add]
  exact hw i hi

theorem wall_rate (s : State) (T n d L : Nat) (p : Point) (r : Direction)
    (hw : ∀ i < n, (rotatePoint r (run s (T+i)).pos).2 < (rotatePoint r p).2+d)
    (hn : (20*L)^(2^d) ≤ n) : L * count s T n p ≤ n := by
  unfold count
  rw [← rotated (run s T) p r n]
  refine rate (s := rotateState r (run s T)) d L (rotatePoint r p).2 ?_
    (rotatePoint r p).1 hn
  intro i hi
  rw [rotate_run,← run_add]
  exact hw i hi

theorem hot_side {s : State} {T n d L : Nat} {p : Point}
    (h : n < L * count s T n p) (hn : (20*L)^(2^d) ≤ n) (r : Direction) :
    ∃ i < n, (rotatePoint r p).2+d ≤ (rotatePoint r (run s (T+i)).pos).2 := by
  apply Classical.byContradiction
  intro hh
  exact Nat.not_le.mpr h (wall_rate s T n d L p r
    (fun i hi => Int.lt_of_not_ge fun he => hh ⟨i,hi,he⟩) hn)

theorem four_sides {s : State} {T n d L : Nat} {p : Point}
    (h : n < L * count s T n p) (hn : (20*L)^(2^d) ≤ n) :
    (∃ i < n, p.1+d ≤ (run s (T+i)).pos.1) ∧
    (∃ i < n, (run s (T+i)).pos.1 ≤ p.1-d) ∧
    (∃ i < n, p.2+d ≤ (run s (T+i)).pos.2) ∧
    (∃ i < n, (run s (T+i)).pos.2 ≤ p.2-d) := by
  refine ⟨hot_side h hn .west,?_,hot_side h hn .north,?_⟩
  · obtain ⟨i,hi,he⟩ := hot_side h hn .east
    exact ⟨i,hi,by simp only [rotatePoint] at he;omega⟩
  · obtain ⟨i,hi,he⟩ := hot_side h hn .south
    exact ⟨i,hi,by simp only [rotatePoint] at he;omega⟩

theorem fixed_depth {s : State} {U : Nat} {Y : Int} {r : Direction}
    (h : ∀ t ≥ U, (rotatePoint r (run s t).pos).2 < Y) (d L : Nat) :
    ∀ T ≥ U, ∀ n ≥ (20*L)^(2^d), ∀ p : Point, Y ≤ (rotatePoint r p).2+d →
      L * count s T n p ≤ n := by
  intro T hT n hn p hp
  exact wall_rate s T n d L p r
    (fun i _ => Int.lt_of_lt_of_le (h (T+i) (by omega)) hp) hn

end LangtonsAnt.Occupation
