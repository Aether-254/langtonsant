import VaultStrip

/-!
# Three-rail shape compatibility without a budget

Four times the stable rank serves as a synthetic time stamp inside
a single lane. This is only for counting Triad.ports, not for transporting
times between lanes or layers.
-/
namespace LangtonsAnt.RankPorts.Vault.Word
open Triad (Rail vector nz)
open Delay (ranked)
variable (w : Word)

private theorem exit_rank {t : Int} {r : Rail} {i : Nat} (s : Bool)
    (hi : i ∈ w.ids t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (w.ids_iff.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (w.ids_iff.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

private def dated (s : Bool) (i : Nat) : Event Int :=
  { w.event s i with time := 4*(Drift.stableRank w.P w.read i : Int) }

private def sequence (s : Bool) (t : Int) : Triad.Row Int :=
  fun r => (w.ids t r).map (w.dated s)

private theorem ordered (side : Bool) (t : Int) :
    Triad.Legal (parity t) (w.sequence side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [sequence, ids, ranked, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := Delay.atRank_ok w.drift nz hk
    simp only [sequence, ids, ranked, List.getElem_map, List.getElem_range, dated]
    have hm := (Delay.ranked_perm w.drift nz _).mem_iff.mpr hi
    have hx := w.exit_rank (t:=t) (r:=r) side hm
    change Drift.stableRank w.P w.read (Delay.atRank vector w.P w.read (Triad.cell w.anchor t r) k) = k at he
    rw [he] at hx
    exact hx
  · rw [Gapped, sequence, ids, ranked, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    have he := (Delay.atRank_ok w.drift nz hi).2
    have hf := (Delay.atRank_ok w.drift nz hj).2
    change Drift.stableRank w.P w.read (Delay.atRank vector w.P w.read (Triad.cell w.anchor t r) i) = i at he
    change Drift.stableRank w.P w.read (Delay.atRank vector w.P w.read (Triad.cell w.anchor t r) j) = j at hf
    simp only [dated,he,hf]
    omega

private theorem lengths_eq (s b a : Bool) (l : Rail) (t : Int) :
    (Triad.ports b (w.sequence s t) a l).length = (Triad.ports b (w.row s t) a l).length := by
  simp only [Triad.ports,port,sequence,row,List.length_map,List.filter_map]
  rfl

theorem compatible_row (s : Bool) (t : Int) :
    Triad.compatible (parity t) (Triad.shape (Triad.ports true (w.row s t)))
      (Triad.shape (Triad.ports false (w.row s t))) = true := by
  simpa only [Triad.shape,w.lengths_eq] using Triad.compatible_ok (w.ordered s t)


end LangtonsAnt.RankPorts.Vault.Word
