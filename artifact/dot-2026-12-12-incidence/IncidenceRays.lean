import IncidenceSquare

/-! A symmetric indexing convention for both walls and both time directions. -/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool} {t r : Bool} {L : Int}

def ray (r : Bool) (P i : Nat) := if r then nextPhase P i else prevPhase P i

theorem ray_lt (r : Bool) (hi : i < P) : ray r P i < P := by
  cases r
  · exact prevPhase_lt hi
  · exact nextPhase_lt (by omega)

theorem ray_back (r : Bool) (hi : i < P) : ray (!r) P (ray r P i) = i := by
  cases r
  · exact nextPhase_prevPhase hi
  · exact prevPhase_nextPhase hi

theorem counted_ray (r : Bool) (P : Nat) (f : Nat → Bool) :
    counted P (fun i => f (ray r P i)) = counted P f := by
  apply Nat.le_antisymm
  · apply image_bound (ray r P)
    · intro i hi h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (ray_lt r hi), h⟩
    · intro i hi _ j hj _ he
      have he' := congrArg (ray (!r) P) he
      rwa [ray_back r hi, ray_back r hj] at he'
  · apply image_bound (ray (!r) P)
    · intro i hi h
      have eq := ray_back (!r) hi
      rw [Bool.not_not] at eq
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (ray_lt _ hi), by simpa only [eq] using h⟩
    · intro i hi _ j hj _ he
      have he' := congrArg (ray (!(!r)) P) he
      rwa [ray_back (!r) hi, ray_back (!r) hj] at he'

/-- The outward wall is the minimum of the oriented coordinate. -/
def orient (t : Bool) (L : Int) := if t then -L else L

def level (t : Bool) (w : Nat → Bool) (i : Nat) := orient t (layer (wordPos w i))

def slope (r t : Bool) (w : Nat → Bool) (i : Nat) :=
  if r then orient t (layerDelta (outDir w i)) else -orient t (layerDelta (inDir w i))

theorem level_ray (r t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) :
    level t w (ray r P i) = level t w i + slope r t w i := by
  cases r
  · have hp := layer_wordPos_prevPhase_of_layer_zero h.1 hv hi
    cases t <;> simp [level, ray, slope, orient] <;> omega
  · have hn := layer_wordPos_nextPhase_of_layer_zero hv hi
    cases t <;> simp [level, ray, slope, orient] <;> omega

theorem slope_ray (r t : Bool) (h : ConsistentWord P w) (hi : i < P) :
    slope (!r) t w (ray r P i) = -slope r t w i := by
  cases r
  · simp [slope, ray, outDir_prevPhase h.1 hi]
  · simp [slope, ray, inDir_nextPhase h.1 hi]

theorem slope_bend (r t : Bool) (hb : bend w i = true) :
    slope r t w i = slope true t w i := by
  unfold bend at hb
  revert hb
  unfold slope
  cases r <;> cases t <;> cases inDir w i <;> cases outDir w i <;> decide

theorem slope_straight (r t : Bool) (hb : bend w i = false) :
    slope (!r) t w i = -slope r t w i := by
  unfold bend at hb
  revert hb
  unfold slope
  cases r <;> cases t <;> cases inDir w i <;> cases outDir w i <;> decide

def apex (t : Bool) (w : Nat → Bool) (i : Nat) :=
  bend w i && decide (slope true t w i = 1)
def valley (t : Bool) (w : Nat → Bool) (i : Nat) :=
  bend w i && decide (slope true t w i = -1)

def through (t : Bool) (w : Nat → Bool) (L : Int) (f : Nat → Bool) (i : Nat) :=
  f i && decide (level t w i ≤ L)
def here (t : Bool) (w : Nat → Bool) (L : Int) (f : Nat → Bool) (i : Nat) :=
  f i && decide (level t w i = L)

abbrev peaks (t : Bool) (w : Nat → Bool) (L : Int) := through t w L (apex t w)
abbrev dips (t : Bool) (w : Nat → Bool) (L : Int) := through t w L (valley t w)
abbrev dip (t : Bool) (w : Nat → Bool) (L : Int) := here t w L (valley t w)

theorem peak_slope (r : Bool) (ha : peaks t w L i = true) :
    bend w i = true ∧ slope r t w i = 1 ∧ level t w i ≤ L := by
  simp only [peaks, through, apex, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨ha.1.1, (slope_bend r t ha.1.1).trans ha.1.2, ha.2⟩

end LangtonsAnt.S120.Incidence
