import ObliqueExamples
import PeriodicWordReduction

/-!
# Finite tests for displacement restrictions on periodic traces

A shape specifies allowed pairwise displacements and admissible drifts.
The only analytic obligation is that adding a sufficiently large number
of drift copies to a valid displacement preserves validity. No effective
bound on a transient is required.
-/

namespace LangtonsAnt.Oblique.Test

def delta (s : State) (i j : Nat) := subPoint (run s j).pos (run s i).pos
def offset (z v : Point) (k : Nat) := addPoint z (scalePoint v k)

structure Shape where
  pair : Point → Bool
  allowed : Point → Bool
  symmetric : ∀ z, pair (negPoint z) = pair z
  far : ∀ z v k, z.1.natAbs < k → z.2.natAbs < k → allowed v = true →
    pair z = true → pair (offset z v k) = true

def Fits (g : Shape) (s : State) := ∀ i j, g.pair (delta s i j) = true

def canPump (g : Shape) (N : Nat) :=
  ∀ s, FiniteSupport s.board → Fits g s →
    ∃ t P : Nat, ∃ v : Point, 0 < P ∧ P ≤ N ∧ HighwayFrom s t P v ∧ g.allowed v = true

variable {s : State} {P : Nat} {v : Point} {g : Shape}

theorem Fits.suffix (h : Fits g s) (T : Nat) : Fits g (run s T) := by
  intro i j
  simpa only [delta,run_add] using h (T+i) (T+j)

theorem delta_swap (s : State) (i j : Nat) : delta s i j = negPoint (delta s j i) := by
  apply Prod.ext <;> simp [delta, negPoint, subPoint] <;> omega

theorem delta_lt {i j : Nat} (hi : i < P) (hj : j < P) (s : State) :
    (delta s i j).1.natAbs < P ∧ (delta s i j).2.natAbs < P := by
  by_cases he : i ≤ j
  · have ha := travel (run s i) (j-i)
    rw [← run_add, Nat.add_sub_of_le he] at ha
    simp only [delta, subPoint]
    omega
  · have ha := travel (run s j) (i-j)
    rw [← run_add, Nat.add_sub_of_le (by omega : j ≤ i)] at ha
    rw [delta_swap]
    simp only [delta, subPoint, negPoint, Int.natAbs_neg]
    omega

theorem delta_blocks (h : HighwayFrom s 0 P v) (i j a k : Nat) :
    delta s (P*a+i) (P*(a+k)+j) = offset (delta s i j) v k := by
  unfold delta
  rw [(h.word_blocks a i).1, (h.word_blocks (a+k) j).1]
  apply Prod.ext <;>
    simp only [offset, subPoint, addPoint, scalePoint, Int.natCast_add, Int.add_mul] <;> omega

def Samples (g : Shape) (s : State) (P : Nat) (v : Point) :=
  ∀ i < P, ∀ j < P, ∀ k < P, g.pair (offset (delta s i j) v k) = true

theorem Fits.samples (h : Fits g s) (hh : HighwayFrom s 0 P v) : Samples g s P v := by
  intro i _ j _ k _
  rw [← delta_blocks hh i j 0 k]
  exact h _ _

theorem Samples.all_shifts (h : Samples g s P v) (hp : 0 < P) (hv : g.allowed v = true)
    {i j : Nat} (hi : i < P) (hj : j < P) (k : Nat) :
    g.pair (offset (delta s i j) v k) = true := by
  by_cases hk : k < P
  · exact h i hi j hj k hk
  have hs := h i hi j hj 0 hp
  have hz : offset (delta s i j) v 0 = delta s i j := by
    apply Prod.ext <;> simp [offset, addPoint, scalePoint]
  rw [hz] at hs
  have hd := delta_lt hi hj s
  exact g.far _ _ _ (by omega) (by omega) hv hs

/-- The unbounded pair quantifier reduces to P³ displacement tests. -/
theorem Samples.fits (h : Samples g s P v) (hp : 0 < P) (hh : HighwayFrom s 0 P v)
    (hv : g.allowed v = true) : Fits g s := by
  have ordered (i j : Nat) (he : i/P ≤ j/P) : g.pair (delta s i j) = true := by
    obtain ⟨k,hk⟩ := Nat.le.dest he
    have hd := h.all_shifts hp hv (Nat.mod_lt i hp) (Nat.mod_lt j hp) k
    rw [← delta_blocks hh (i%P) (j%P) (i/P) k, hk, Nat.div_add_mod, Nat.div_add_mod] at hd
    exact hd
  intro i j
  rcases Nat.le_total (i/P) (j/P) with he | he
  · exact ordered _ _ he
  · rw [delta_swap,g.symmetric]
    exact ordered _ _ he

end LangtonsAnt.Oblique.Test
