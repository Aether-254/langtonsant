import GulfRevenue

/-!
# Compatibility in one arbitrarily named lane

No finite bound on the number of lanes is assumed. At a fixed layer
and residue, a synthetic list of events with four ticks between stable
ranks suffices to bound the four port cardinalities. The synthetic
dates play no role in the transport across a cut.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light
open RankPorts (Event Alternating Gapped alternating_iff parity laneOK)
open RankPorts.Delay (ranked atRank ranked_perm atRank_ok)

variable {P : Nat} {r : Nat → Bool} {t : Int} {l : Int}

def slot (P : Nat) (r : Nat → Bool) (t : Int) (s a : Bool) (l : Int) : Nat :=
  (Current.port P r t (if a then alpha r else beta r) s).countP (fun i => lane P r i == l)

def cell (P : Nat) (r : Nat → Bool) (t l : Int) :=
  (layerPhases P r t).filter (fun i => lane P r i == l)

theorem slot_cell (P : Nat) (r : Nat → Bool) (t : Int) (s a : Bool) (l : Int) :
    slot P r t s a l = (cell P r t l).countP (fun i =>
      (if a then alpha r i else beta r i) == s) := by
  simp only [slot,Current.port,cell,List.countP_filter]
  apply List.countP_congr
  intro i _
  cases a <;> rw [Bool.and_comm] <;> rfl

private theorem eq_cell (hz : layer (wordDrift P r)=0)
    {i : Nat} (hi : i∈cell P r t l) :
    cell P r t l = Drift.classPhases (wordDrift P r) P r (wordPos r i) := by
  obtain ⟨hi,hl⟩ := List.mem_filter.mp hi
  have ht := (mem_layerPhases.mp hi).2
  rw [beq_iff_eq] at hl
  simp only [cell,layerPhases,List.filter_filter,Drift.classPhases]
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp [same_lane_iff hz,atRow,ht,hl,and_comm]

private def stamp (P : Nat) (r : Nat → Bool) (s : Bool) (i : Nat) : Event Int :=
  ⟨4*(Drift.stableRank P r i:Int),alpha r i==s,beta r i==s⟩

private def line (P : Nat) (r : Nat → Bool) (s : Bool) (i : Nat) :=
  (ranked (wordDrift P r) P r (wordPos r i)).map (stamp P r s)

private theorem exit_rank (h : ConsistentWord P r) (s : Bool)
    {i : Nat} (hi : i ∈ layerPhases P r t) :
    (stamp P r s i).exits = ((stamp P r s i).enters ^^
      (parity t ^^ decide (Drift.stableRank P r i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color h (mem_layerPhases.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir r i).horizontal := by
    rw [inDir_horizontal_eq, (mem_layerPhases.mp hi).2]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir r i) (r i)

private theorem ordered (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hn : wordDrift P r ≠ (0,0)) (s : Bool) {i : Nat} (hi : i∈cell P r t l) :
    Alternating (parity t) (line P r s i) ∧ Gapped (line P r s i) := by
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [line, ranked, List.length_map, List.length_range] at hk
    obtain ⟨hj, he⟩ := atRank_ok rfl hn hk
    rw [←eq_cell hz hi] at hj
    have hx := exit_rank h s (List.mem_filter.mp hj).1
    change Drift.stableRank P r (atRank (wordDrift P r) P r (wordPos r i) k) = k at he
    rw [he] at hx
    simp only [line,ranked,List.getElem_map,List.getElem_range]
    exact hx
  · rw [Gapped,line,ranked,List.pairwise_map,List.pairwise_map,List.pairwise_iff_getElem]
    intro j k hj hk hjk
    rw [List.getElem_range,List.getElem_range]
    rw [List.length_range] at hj hk
    have he := (atRank_ok rfl hn hj).2
    have hf := (atRank_ok rfl hn hk).2
    change Drift.stableRank P r (atRank (wordDrift P r) P r (wordPos r i) j) = j at he
    change Drift.stableRank P r (atRank (wordDrift P r) P r (wordPos r i) k) = k at hf
    simp only [stamp,he,hf]
    omega

private theorem cardinal (hz : layer (wordDrift P r)=0)
    (hn : wordDrift P r ≠ (0,0)) (s b a : Bool) {i : Nat} (hi : i∈cell P r t l) :
    (RankPorts.port b a (line P r s i)).length =
      slot P r t (if b then s else !s) a l := by
  simp only [RankPorts.port,line,List.length_map,List.filter_map,←List.countP_eq_length_filter]
  rw [slot_cell,eq_cell hz hi]
  apply (ranked_perm rfl hn _).countP_congr
  intro j _
  cases b <;> cases a <;> cases s <;> simp [stamp]

theorem compatible (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hn : wordDrift P r ≠ (0,0)) (t : Int) (s : Bool) (l : Int) :
    laneOK (parity t) (slot P r t s true l) (slot P r t s false l)
      (slot P r t (!s) true l) (slot P r t (!s) false l)=true := by
  by_cases hc : cell P r t l=[]
  · simp only [slot_cell,hc,List.countP_nil]
    cases parity t <;> rfl
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hc
  have hm := (Bool.and_eq_true_iff.mp (RankPorts.compatible_ok
    (v:=fun _ => line P r s i) (fun _ => ordered h hz hn s hi))).1
  simp only [RankPorts.shape,RankPorts.ports,fun b a => cardinal hz hn s b a hi,
    Bool.false_eq_true,↓reduceIte] at hm
  exact hm

end LangtonsAnt.OddTransit.Pelagic
