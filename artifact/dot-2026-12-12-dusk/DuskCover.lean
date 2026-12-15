import DuskClock

/-!
# Legality and reserves under the generalized projection

This is the same ranked model of the two wall faces as TwinClock.
Only fitting the centered times uses the new projection cutoff.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open TwoCellDiagonal Peek WideRelabel
variable (w : Word)

private theorem rank_index {k : Nat} {t : Int} {r : Bool}
    (hk : k < classMult w.P w.read t r) :
    phaseOfRank w.P w.read t r k ∈ classPhases2 w.P w.read t r ∧
    Drift.stableRank w.P w.read (phaseOfRank w.P w.read t r k) = k := by
  obtain ⟨i, hi, he⟩ := Drift.stableRank_surjective_on_class
    (c := classRep t r) w.drift drift_two_negTwo_ne_zero hk
  let l := (classPhases2 w.P w.read t r).filter fun j =>
    decide (Drift.stableRank w.P w.read j = k)
  have h : i ∈ l := List.mem_filter.mpr ⟨hi, decide_eq_true he⟩
  have hh : l.headD 0 ∈ l := by
    cases hl : l with
    | nil => exact False.elim (List.ne_nil_of_mem h hl)
    | cons a tl => exact List.mem_cons_self
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hh
  exact ⟨ha, of_decide_eq_true hb⟩

private theorem switch_lane {t : Int} {r : Bool} {i : Nat} (s : Bool)
    (hi : i ∈ classPhases2 w.P w.read t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (mem_classPhases2.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (mem_classPhases2.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

theorem project_legal (hw : w.Projectable) (side : Bool) (t : Int) (ht : w.active t) : Legal (parity t) (w.row side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [row, rankedClassPhases, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := w.rank_index hk
    simp only [row, rankedClassPhases, List.getElem_map, List.getElem_range]
    simpa only [he] using w.switch_lane side hi
  · rw [Gapped, row, rankedClassPhases, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    obtain ⟨hi, ei⟩ := w.rank_index hi
    obtain ⟨hj, ej⟩ := w.rank_index hj
    exact w.window.twin_gap w.horizon w.read hw.1 w.ok w.drift
      (w.live_of_class ht hi) (w.live_of_class ht hj) hi hj (by rw [show w.window.period = w.P from rfl,ei,ej];exact hij)

theorem project_strip_legal (ht : w.Projectable) {s : Bool} (hs : s = w.side)
    {d : Nat} (hd : d < w.depth) : Legal (odd d) (w.strip s d) := by
  rw [← w.layerAt_parity s d]
  exact w.project_legal ht s _ (w.active_layer hs hd)

theorem project_strip_small (ht : w.Projectable) (s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.strip s d b, Small e.time := by
  intro b e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ht.2 i

theorem project_view_legal (ht : w.Projectable) (f s : Bool) (d : Nat) (hs : s = w.side) (hd : d < w.depth) : Legal (odd d) (w.view f s d) :=
  WideRelabel.legal _ _ (w.project_strip_legal ht hs hd)

theorem project_view_small (ht : w.Projectable) (f s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.view f s d b, Small e.time := by
  intro b e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  simpa [Event.retime,bias] using w.project_strip_small ht s d (b ^^ f) y hy

theorem project_beyond_match (ht : w.Projectable) (f s : Bool) (d : Nat) (hs : s = w.side) (hd : d < w.depth) :
    compatible (odd d) (shape (w.face f s d)) (w.beyond f s d) = true := by
  rw [w.face_eq]
  exact compatible_ok (w.project_view_legal ht f s d hs hd)

theorem project_reserve_ok (ht : w.Projectable) (f s : Bool) (d n : Nat)
    (hs : s = w.side) (hd : d ≤ n) (hn : n ≤ w.depth) :
    w.mass s d + TwinWall.reserve d n (shape (w.face f s d)) ≤ w.mass s n := by
  have hw := w.depth_le
  have hgap := w.gap_ok s hd (by omega : n ≤ w.span)
  rw [TwinWall.reserve]
  split
  next => omega
  next =>
    have hy : 0 < total (w.beyond f s d) := by
      rw [w.beyond_total]; exact w.cross_pos s (by omega)
    have h := w.project_beyond_match ht f s d hs (by omega)
    have h₁ := (first_ok h (w.face_valid f s d) (w.beyond_valid f s d) hy).1
    rw [w.beyond_total] at h₁
    have h₂ := w.gap_ok s (d:=d+1) (n:=n) (by omega) (by omega)
    rw [w.mass_step] at h₂
    dsimp only
    split
    next => omega
    next =>
      have hz : 0 < total (w.beyond f s (d+1)) := by
        rw [w.beyond_total]; exact w.cross_pos s (by omega)
      have h' := w.project_beyond_match ht f s (d+1) hs (by omega)
      have he : odd (d+1) = !(odd d) := by
        by_cases h : d%2=1
        · simp [odd, h, show (d+1)%2 ≠ 1 by omega]
        · simp [odd, h, show (d+1)%2 = 1 by omega]
      rw [he,w.beyond_shape] at h'
      have h₃ := pair_ok (w.face_valid f s d) (w.beyond_valid f s d)
        (w.beyond_valid f s (d+1)) hy hz h h'
      rw [w.beyond_total,w.beyond_total] at h₃
      have h₄ := w.gap_ok s (d:=d+1+1) (n:=n) (by omega) (by omega)
      rw [w.mass_step,w.mass_step] at h₄
      rw [show d+1+1 = d+2 from rfl] at h₄
      rw [Nat.max_def]
      split <;> omega

end LangtonsAnt.RankPorts.TwinWall.Word
