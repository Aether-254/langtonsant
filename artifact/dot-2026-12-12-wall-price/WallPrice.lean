import WallCore

/-!
# Both diagonal walls pay for a full four ticks per gap

At width six or larger, use the two disjoint two-row bonuses.
The small overlap cases are handled in WallCore. The period congruence
then improves the price by another two ticks at odd winding.
-/

namespace LangtonsAnt.OddTransit.Wall
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

def visits (P : Nat) (r : Nat → Bool) (t : Int) :=
  (layerPhases P r t).length

def tally (P : Nat) (r : Nat → Bool) (t : Int) :=
  (((List.range P).filter fun i => decide (i % 2 = 1)).filter fun i =>
    decide (layer (wordPos r i) ≤ t)).length

theorem tally_le (P : Nat) (r : Nat → Bool) (t : Int) :
    tally P r t ≤ P / 2 := by
  have hc (n : Nat) :
      ((List.range n).filter fun i => decide (i % 2 = 1)).length = n / 2 := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.filter_append,List.length_append,ih]
      by_cases hi : i % 2 = 1 <;> simp [hi] <;> omega
  rw [← hc P]
  exact List.length_filter_le _ _

theorem add_row (P : Nat) (r : Nat → Bool) {t u : Int} (hlt : t < u) (hu : u % 2 = 1) :
    tally P r t + visits P r u ≤ tally P r u := by
  let odds := (List.range P).filter fun i => decide (i % 2 = 1)
  let low (a : Int) := odds.filter fun i => decide (layer (wordPos r i) ≤ a)
  have hn : (low t ++ layerPhases P r u).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_range.filter _).filter _,
      layerPhases_nodup _ _ _,?_⟩
    rintro i hi _ hj rfl
    have he := (mem_layerPhases.mp hj).2
    simp only [low,List.mem_filter,decide_eq_true_eq] at hi
    omega
  have hs : low t ++ layerPhases P r u ⊆ low u := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · simp only [low,List.mem_filter,decide_eq_true_eq] at hi ⊢
      exact ⟨hi.1,Int.le_trans hi.2 (Int.le_of_lt hlt)⟩
    · obtain ⟨hip,he⟩ := mem_layerPhases.mp hi
      have := layer_wordPos_parity r i
      simp only [low,odds,List.mem_filter,List.mem_range,decide_eq_true_eq]
      omega
  have hc := hn.length_le_of_subset hs
  rw [List.length_append] at hc
  exact hc

theorem one_row (P : Nat) (r : Nat → Bool) {t : Int} (ht : t % 2 = 1) :
    visits P r t ≤ tally P r t :=
  Nat.le_trans (Nat.le_add_left _ _) (add_row P r (t:=t-1) (by omega) ht)

/-- Between any two odd rows, each strictly interior pair of gaps
    contributes at least four odd phases. -/
theorem middle (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    {t : Int} (ht : botLayer P r ≤ t) (ho : t % 2 = 1)
    (n : Nat) (hu : t + 2 * (n : Int) < topLayer P r) :
    tally P r t + 4 * n ≤ tally P r (t + 2 * (n : Int)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    let u := t + 2 * ((n+1 : Nat) : Int)
    have odd : u % 2 = 1 := by unfold u;omega
    have hf : 4 ≤ visits P r u := four h hz (by unfold u;omega) hu odd
    have hh := add_row P r (t:=t + 2*(n:Int)) (by unfold u;omega) odd
    change tally P r t + 4 * (n+1) ≤ tally P r u
    omega

/-- Reusable two-ended ledger: lower prefix through B, upper suffix
    beginning at U, with 4 visits guaranteed for each intervening odd
    row. The upper suffix may be charged in several separate steps
    using `add_row`. -/
theorem bridge (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    {B U : Int} (hb : botLayer P r ≤ B) (hu : U ≤ topLayer P r)
    (ho : B % 2 = 1) (hp : U % 2 = 1) (hlt : B < U) :
    (tally P r B : Int) + 2*(U-B-2) + visits P r U ≤ (tally P r U : Int) := by
  let n := (U-B-2).toNat / 2
  have hn : B + 2*(n:Int) = U-2 := by unfold n;omega
  have ha := middle h hz hb ho n (by omega)
  rw [hn] at ha
  have hb' := add_row P r (t:=U-2) (by omega) hp
  omega

theorem six_up (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : 6 ≤ layerWidth P r) : 2*layerWidth P r ≤ ((P/2 : Nat) : Int) := by
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have ha := six h hz (lanes h hz) (by omega) true
  have hd := six h hz (lanes h hz) (by omega) false
  simp only [row,Bool.false_eq_true,↓reduceIte,Int.sub_zero,Int.add_zero] at ha hd
  have h₁ := one_row P r hb
  have h₂ := add_row P r (t:=botLayer P r) (u:=botLayer P r + 2) (by omega) (by omega)
  have h₃ := bridge h hz (B:=botLayer P r + 2) (U:=topLayer P r - 2)
    (by omega) (by omega) (by omega) (by omega) (by unfold layerWidth at hw;omega)
  have h₄ := add_row P r (t:=topLayer P r - 2) (by omega) ht
  have h₅ := tally_le P r (topLayer P r)
  unfold visits at *
  unfold layerWidth
  omega

theorem half_price (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    2*layerWidth P r ≤ ((P/2 : Nat) : Int) := by
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have hw := layerWidth_ge_two_of_layer_zero h hz
  have he := layerWidth_even_of_layer_zero h hz
  have hl := one_row P r hb
  have hu := tally_le P r (topLayer P r)
  have dc : layerWidth P r = 2 ∨ layerWidth P r = 4 ∨ 6 ≤ layerWidth P r := by omega
  rcases dc with hw|hw|hw
  · have ha := width_two h hz hw true
    have hd := width_two h hz hw false
    simp [row] at ha hd
    have hn := add_row P r (t:=botLayer P r) (by unfold layerWidth at hw;omega) ht
    unfold visits at *
    omega
  · have ha := width_four h hz hw
    have hd := add_row P r (t:=botLayer P r) (u:=botLayer P r + 2) (by omega) (by omega)
    have hn := add_row P r (t:=botLayer P r + 2) (by unfold layerWidth at hw;omega) ht
    unfold visits at *
    omega
  · exact six_up h hz hw

/-- Every consistent diagonal word pays at least four ticks per
    transverse gap, plus two ticks when the drift component is odd. -/
theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    4 * layerWidth P r + 2 * ((wordDrift P r).1 % 2) ≤ (P : Int) := by
  have := half_price h hz
  have := period_ledger h hz
  have := wake_parity h hz
  omega

/-- Exact physical form with no fixed period, heading or winding. -/
theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W % 2 = 0 ∧
      4 * W + 2 * ((v.1.natAbs : Int) % 2) ≤ (P : Int) := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hle := period_width hw hz
  rw [hd] at hle
  exact ⟨_,hwW,layerWidth_even_of_layer_zero hw hz,hle⟩

end LangtonsAnt.OddTransit.Wall
