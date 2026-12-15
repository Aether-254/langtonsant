import ReefRank

/-!
# Single-cell traffic and lane transport
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}
variable {l u : Int} {i : Nat}

theorem split_slots (P : Nat) (r : Nat → Bool) (t : Int) (s a : Bool) (l : Int) :
    slot P r t s a l + slot P r t (!s) a l = (cell P r t l).length := by
  rw [slot_cell,slot_cell]
  induction cell P r t l with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.countP_cons,List.length_cons]
    generalize (if a then alpha r i else beta r i) = b
    cases s <;> cases b <;> simp at ih ⊢ <;> omega

theorem blank (hs : slot P r t s true l = 0) (hi : i∈cell P r t l) :
    alpha r i = !s := by
  rw [slot_cell,List.countP_eq_zero] at hs
  have := hs i hi
  cases s <;> simpa using this

theorem forced (hs : slot P r t (!s) false l=0) (hi : i∈cell P r t l) :
    beta r i = s := by
  rw [slot_cell,List.countP_eq_zero] at hs
  exact Bool.not_eq_not.mp (by simpa using hs i hi)

theorem bright (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hc : (cell P r t l).length ≤ 3) (hs : 2 ≤ slot P r t s true l) :
    ∃ i∈cell P r t l, alpha r i=s ∧ r i=false := by
  apply Classical.byContradiction
  intro hn
  rw [slot_cell,List.countP_eq_length_filter] at hs
  let d := (cell P r t l).filter (fun i => alpha r i == s)
  change 2 ≤ d.length at hs
  have nd : d.Nodup := ((layerPhases_nodup _ _ _).filter _).filter _
  have hd {i : Nat} (hi : i∈d) : i∈cell P r t l ∧ Drift.stableRank P r i = 1 := by
    obtain ⟨hh,he⟩ := List.mem_filter.mp hi
    have fw : r i=true := by
      cases e : r i
      · exact (hn ⟨i,hh,beq_iff_eq.mp he,e⟩).elim
      · rfl
    rw [Drift.consistentWord_stableRank_color h (phase_lt hh),decide_eq_true_eq] at fw
    have := rank_lt h hz hh
    exact ⟨hh,by omega⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil d (by intro he;rw [he] at hs;contradiction)
  have sub : d ⊆ [i] := by
    intro j hj
    have he := rank_unique h hz (hd hj).1 (hd hi).1 ((hd hj).2.trans (hd hi).2.symm)
    simp [he]
  have : d.length ≤ 1 := nd.length_le_of_subset sub
  omega

theorem even_white (hi : i∈cell P r t l) (ht : t%2=0) (hc : r i=false) :
    alpha r i = !beta r i := by
  have hh := inDir_horizontal_eq r i
  rw [(mem_layerPhases.mp (List.mem_filter.mp hi).1).2] at hh
  cases hd : inDir r i <;>
    simp [hd,alpha,beta,outDir,turn,Direction.right,hc,Direction.horizontal,ht] at hh ⊢

theorem odd_return (hi : i∈cell P r t l) (ht : t%2=1) (he : alpha r i = beta r i) :
    r i=false := by
  have hh := inDir_horizontal_eq r i
  rw [(mem_layerPhases.mp (List.mem_filter.mp hi).1).2] at hh
  cases hd : inDir r i <;> cases hc : r i <;>
    simp [hd,alpha,beta,outDir,turn,Direction.left,hc,Direction.horizontal,ht] at hh he ⊢

def tick (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  (wordDrift P r).1 - stride t s * (P:Int)

theorem forward (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hi : i∈cell P r t l) (hb : beta r i=s)
    (he : (l+stride t s)%(wordDrift P r).1=u) :
    nextPhase P i∈cell P r (edge t s) u ∧ alpha r (nextPhase P i)=(!s) ∧
    score P r (nextPhase P i) = score P r i + tick P r t s := by
  obtain ⟨hr,hl⟩ := List.mem_filter.mp hi
  rw [beq_iff_eq] at hl
  have hp : i ∈ port P r t (beta r) s := List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr hb⟩
  obtain ⟨hm,ha⟩ := List.mem_filter.mp ((cut h hz t s).mem_iff.mp
    (List.mem_map.mpr ⟨i,hp,rfl⟩))
  obtain ⟨hi,hs⟩ := stride_step hp
  refine ⟨List.mem_filter.mpr ⟨hm,beq_iff_eq.mpr ?_⟩,beq_iff_eq.mp ha,?_⟩
  · rw [←he,←hl,Light.lane,Light.lane,Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hw := lane_step hi r
    rw [hs] at hw
    rw [←Int.sub_sub]
    exact Int.emod_eq_zero_of_dvd hw
  · rw [score_step hi,hs,tick]
    omega

theorem backward (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hi : i∈cell P r (edge t s) u) (ha : alpha r i=(!s))
    (he : (l+stride t s)%(wordDrift P r).1=u) (hl : l%(wordDrift P r).1=l) :
    ∃ j∈cell P r t l, beta r j=s ∧ nextPhase P j=i ∧
      score P r i = score P r j + tick P r t s := by
  obtain ⟨hr,hu⟩ := List.mem_filter.mp hi
  have hp : i ∈ port P r (edge t s) (alpha r) (!s) :=
    List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr ha⟩
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp ((cut h hz t s).mem_iff.mpr hp)
  obtain ⟨hj',hs⟩ := stride_step hj
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hj
  refine ⟨j,List.mem_filter.mpr ⟨hm,beq_iff_eq.mpr ?_⟩,beq_iff_eq.mp hb,hji,?_⟩
  · have hw := lane_step hj' r
    rw [hs,hji] at hw
    have he' : ((wordPos r j).1+stride t s)%(wordDrift P r).1 =
        (l+stride t s)%(wordDrift P r).1 := by
      rw [he,←beq_iff_eq.mp hu,Light.lane,eq_comm,Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.sub_sub]
      exact Int.emod_eq_zero_of_dvd hw
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at he'
    rw [show (wordPos r j).1+stride t s-(l+stride t s)=(wordPos r j).1-l by omega,
      ←Int.emod_eq_emod_iff_emod_sub_eq_zero,hl] at he'
    exact he'
  · rw [←hji,score_step hj',hs,tick]
    omega

end LangtonsAnt.OddTransit.Reef
