import TwinFace
import RankedPeek

/-!
# Arbitrary-period compatible faces

A wall projector uses a compressed clock, whose gap theorem needs a
budget. For shape-only results we do not need this clock: timestamp each
event by four times its stable rank in its lane. This does not describe
a physical traversal and is not used to transfer times between rows.
Only the four cardinalities are transported, via the ordinary
`compatible_ok` theorem. In particular there is no period, depth or
trimmed-window hypothesis.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open TwoCellDiagonal Peek

variable (w : Word)

private theorem rank_slot {k : Nat} {t : Int} {r : Bool}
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

private theorem exit_rank {t : Int} {r : Bool} {i : Nat} (s : Bool)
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


private def dated (s : Bool) (i : Nat) : Event Int :=
  { w.event s i with time := 4*(Drift.stableRank w.P w.read i : Int) }

private def sequence (s : Bool) (t : Int) : Row Int :=
  fun r => (rankedClassPhases w.P w.read t r).map (w.dated s)

private theorem ordered (s : Bool) (t : Int) : Legal (parity t) (w.sequence s t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [sequence, rankedClassPhases, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := w.rank_slot hk
    simp only [sequence, rankedClassPhases, List.getElem_map, List.getElem_range, dated]
    simpa only [he] using w.exit_rank s hi
  · rw [Gapped, sequence, rankedClassPhases, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    have he := (w.rank_slot hi).2
    have hf := (w.rank_slot hj).2
    simp only [dated,he,hf]
    omega

private theorem lengths_eq (s b a l : Bool) (t : Int) :
    (ports b (w.sequence s t) a l).length = (ports b (w.row s t) a l).length := by
  simp only [ports,port,sequence,row,List.length_map,List.filter_map]
  rfl

theorem compatible_row (s : Bool) (t : Int) :
    compatible (parity t) (shape (ports true (w.row s t)))
      (shape (ports false (w.row s t))) = true := by
  simpa only [shape,w.lengths_eq] using compatible_ok (w.ordered s t)

theorem compatible_strip (s : Bool) (d : Nat) :
    compatible (odd d) (shape (w.front s d)) (shape (ports false (w.strip s d))) = true := by
  rw [← w.layerAt_parity]
  exact w.compatible_row s _

end LangtonsAnt.RankPorts.TwinWall.Word
