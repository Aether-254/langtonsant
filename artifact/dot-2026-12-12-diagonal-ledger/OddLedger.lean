import OddTransit
import DiagonalFrame

/-!
# Transverse span from the checkerboard ledger

Count black reads at odd phases, which are exactly the phases with odd
`x + y` because the word starts at the origin. Through traffic across an
interior odd layer needs two such reads. The stable-rank turn sum counts
the leftover white reads by odd-multiplicity classes modulo the *full*
drift, not by distinct cells visited between phases 0 and P. In
particular each wall contributes at least one leftover white read.

No fixed drift, horizon, or numerical search is used here.
-/

namespace LangtonsAnt.OddTransit
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

def darkVisits (P : Nat) (r : Nat → Bool) : List Nat :=
  (List.range P).filter fun i => decide (i % 2 = 1) && r i

def wake (P : Nat) (r : Nat → Bool) : List Nat :=
  (oddClassReps P r).filter fun i => decide (i % 2 = 1)

theorem mem_darkVisits {i : Nat} :
    i ∈ darkVisits P r ↔ i < P ∧ i % 2 = 1 ∧ r i = true := by
  simp [darkVisits]

private def oddWeight (i : Nat) : Int := if i % 2 = 1 then 1 else 0

private theorem count_signed (r : Nat → Bool) (l : List Nat) :
    (l.map fun i => oddWeight i * turnSign (r i)).sum +
      2 * ((l.filter fun i => decide (i % 2 = 1) && r i).length : Int) =
        ((l.filter fun i => decide (i % 2 = 1)).length : Int) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hi : i % 2 = 1 <;> cases hr : r i <;>
      simp [oddWeight, turnSign, hi, hr] at ih ⊢ <;> omega

private theorem count_weight (l : List Nat) :
    (l.map oddWeight).sum =
      ((l.filter fun i => decide (i % 2 = 1)).length : Int) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hi : i % 2 = 1 <;> simp [oddWeight, hi] at ih ⊢ <;> omega

private theorem count_odd (P : Nat) :
    ((List.range P).filter fun i => decide (i % 2 = 1)).length = P / 2 := by
  induction P with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hi : i % 2 = 1 <;> simp [hi] <;> omega

/-- An exact period decomposition on the odd checkerboard. -/
theorem period_ledger (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    P = 4 * (darkVisits P r).length + 2 * (wake P r).length := by
  have hsum := h.sum_weighted_turnSign oddWeight (by
    intro i j _ _ hij
    have := layer_eq_of_sameClass hz hij
    have := layer_wordPos_parity r i
    have := layer_wordPos_parity r j
    have he : i % 2 = j % 2 := by omega
    simp [oddWeight, he])
  have eq := count_signed r (List.range P)
  rw [hsum, count_weight, count_odd] at eq
  have he := layer_wordPos_parity r P
  change layer (wordPos r P) = 0 at hz
  unfold darkVisits wake
  omega

/-- Two distinct walls supply two odd-multiplicity quotient classes. -/
theorem wake_two (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    2 ≤ (wake P r).length := by
  obtain ⟨i, hi, ei⟩ := exists_topLayer_phase (w := r) h.period_pos
  obtain ⟨j, hj, ej⟩ := exists_botLayer_phase (w := r) h.period_pos
  obtain ⟨_,_,_,_,_,_,_,ti,_⟩ := topLayer_phase_rigid_of_layer_zero h hz hi ei
  obtain ⟨_,_,_,_,_,_,_,bj,_⟩ := botLayer_phase_rigid_of_layer_zero h hz hj ej
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have hw := layerWidth_ge_two_of_layer_zero h hz
  unfold layerWidth at hw
  have hn : [i,j].Nodup := by simp; intro he; subst i; omega
  have hsub : [i,j] ⊆ wake P r := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [wake, List.mem_filter, decide_eq_true_eq]
    rcases ha with rfl | rfl
    · exact ⟨ti, by have := layer_wordPos_parity r a; omega⟩
    · exact ⟨bj, by have := layer_wordPos_parity r a; omega⟩
  exact hn.length_le_of_subset hsub

private def below (P : Nat) (r : Nat → Bool) (n : Nat) :=
  (darkVisits P r).filter fun i => decide (layer (wordPos r i) ≤ botLayer P r + 2 * (n : Int))

private theorem pay (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (n : Nat) (hu : botLayer P r + 2 * (n : Int) < topLayer P r) :
    2 * n ≤ (below P r n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    let t := botLayer P r + 2 * ((n+1 : Nat) : Int)
    have hl : botLayer P r < t := by unfold t; omega
    have ht : t % 2 = 1 := by
      have := botLayer_odd_of_layer_zero h hz
      unfold t
      omega
    obtain ⟨i, hi, ai, bi⟩ := through h hz hl hu true
    obtain ⟨j, hj, aj, bj⟩ := through h hz hl hu false
    have ci := black_of_through hi ht ai bi
    have cj := black_of_through hj ht aj bj
    obtain ⟨pi, ei⟩ := mem_layerPhases.mp hi
    obtain ⟨pj, ej⟩ := mem_layerPhases.mp hj
    have di : i ∈ darkVisits P r :=
      mem_darkVisits.mpr ⟨pi, by have := layer_wordPos_parity r i; omega, ci⟩
    have dj : j ∈ darkVisits P r :=
      mem_darkVisits.mpr ⟨pj, by have := layer_wordPos_parity r j; omega, cj⟩
    have hn : (i :: j :: below P r n).Nodup := by
      have ne : i ≠ j := by intro he; subst j; simp [bi] at bj
      have ni : i ∉ below P r n := by
        simp only [below, List.mem_filter, decide_eq_true_eq]; omega
      have nj : j ∉ below P r n := by
        simp only [below, List.mem_filter, decide_eq_true_eq]; omega
      exact List.nodup_cons.mpr ⟨by simp [ne, ni],
        List.nodup_cons.mpr ⟨nj, ((List.nodup_range.filter _).filter _)⟩⟩
    have hs : i :: j :: below P r n ⊆ below P r (n + 1) := by
      intro a ha
      simp only [List.mem_cons, below, List.mem_filter, decide_eq_true_eq] at ha ⊢
      rcases ha with rfl | rfl | ⟨ha, hu'⟩
      · exact ⟨di, Int.le_of_eq ei⟩
      · exact ⟨dj, Int.le_of_eq ej⟩
      · exact ⟨ha, by omega⟩
    have le := hn.length_le_of_subset hs
    simp only [List.length_cons] at le
    omega

theorem dark_floor (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    layerWidth P r - 2 ≤ ((darkVisits P r).length : Int) := by
  have hw := layerWidth_ge_two_of_layer_zero h hz
  have he := layerWidth_even_of_layer_zero h hz
  let n := (layerWidth P r).toNat / 2 - 1
  have hn : 2 * (n : Int) = layerWidth P r - 2 := by unfold n; omega
  have hp := pay h hz n (by unfold layerWidth at hn; omega)
  have hb : (below P r n).length ≤ (darkVisits P r).length := List.length_filter_le _ _
  omega

/-- Width price retaining the actual count of odd wake classes. -/
theorem period_wake_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    4 * layerWidth P r - 8 + 2 * ((wake P r).length : Int) ≤ (P : Int) := by
  have := period_ledger h hz
  have := dark_floor h hz
  omega

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    4 * layerWidth P r - 4 ≤ (P : Int) := by
  have := period_wake_width h hz
  have := wake_two h hz
  omega

theorem tight_iff (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    (P : Int) = 4 * layerWidth P r - 4 ↔
      ((darkVisits P r).length : Int) = layerWidth P r - 2 ∧ (wake P r).length = 2 := by
  have := period_ledger h hz
  have := wake_two h hz
  have := dark_floor h hz
  omega

private theorem horizontal_clock (r : Nat → Bool) (i : Nat) :
    (2 * (wordPos r i).1 -
      (if (inDir r i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos r i) (turn (r i) (inDir r i))).1 -
      (if (turn (r i) (inDir r i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir r i <;> cases hc : r i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega


theorem wake_parity (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    ((wake P r).length : Int) % 2 = (wordDrift P r).1 % 2 := by
  have hh : inDir r P = .north := h.1
  have hp := horizontal_clock r P
  rw [hh] at hp
  simp only [Direction.horizontal, Bool.false_eq_true, ↓reduceIte] at hp
  have he := period_ledger h hz
  change ((wake P r).length : Int) % 2 = (wordPos r P).1 % 2
  omega

/-- The width price improves by two ticks for an odd drift component. -/
theorem period_width_parity (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    4 * layerWidth P r - 4 + 2 * ((wordDrift P r).1 % 2) ≤ (P : Int) := by
  have := period_wake_width h hz
  have := wake_two h hz
  have := wake_parity h hz
  omega

theorem parity_tight_iff (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    (P : Int) = 4 * layerWidth P r - 4 + 2 * ((wordDrift P r).1 % 2) ↔
      ((darkVisits P r).length : Int) = layerWidth P r - 2 ∧
      ((wake P r).length : Int) = 2 + (wordDrift P r).1 % 2 := by
  have := period_ledger h hz
  have := wake_two h hz
  have := dark_floor h hz
  have := wake_parity h hz
  omega

/-- Every finite-support diagonal highway obeys the parity-adjusted price
on its *attained* transverse span, with no phase alignment assumed. -/
theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W % 2 = 0 ∧
      4 * W - 4 + 2 * ((v.1.natAbs : Int) % 2) ≤ (P : Int) := by
  obtain ⟨w, hw, hd, hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd, layer, weight]; omega
  have hle := period_width_parity hw hz
  rw [hd] at hle
  exact ⟨_, hwW, layerWidth_even_of_layer_zero hw hz, hle⟩

end LangtonsAnt.OddTransit
