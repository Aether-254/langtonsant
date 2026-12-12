import CyclicFrontPorts
import S122ExtremalLedger

/-!
# Rank-zero inward white ports at both rims

For a consistent word of drift (m,−m) and exact span ten, every fresh
east record is a rank-zero inward white turn at distance 0, 2 or 4 from
the top. The step just after each fresh south record has the corresponding
property at the bottom. Counting these injections gives two lower bounds
on the extremal flow ledgers, independent of primitivity.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner

open DiagonalMultipleLanes TwoCellDiagonal S120

variable {i j P m : Nat} {w : Nat → Bool}

/-- Passing from an east record to itself, or from a south record to its
westward successor, preserves the record coordinate. In the latter case
the previous cell on the new row is different. No earlier occurrence of
the selected point, including one in a prior copy, is possible. -/
theorem first_rank_zero {u : Bool} (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hr : record u P m w i = true)
    (hj : j ≤ i+1) (hl : level u w j = level u w i)
    (hn : i < j → wordPos w i ≠ wordPos w j) :
    Drift.stableRank P w j = 0 := by
  have hrecord : PastPeriodRecord P (level u w) m i :=
    (cyclicRecordCheck_iff (by omega : (0:Int) < m)).mp hr
  suffices hp : priorPhases P w j = [] by rw [Drift.stableRank,hp]; rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have hv : wordDrift P w ≠ (0,0) := by rw [hd]; exact diagDrift_ne_zero hm
  obtain ⟨hap,hpre⟩ := (mem_priorPhases hv j a).mp ha
  rcases hpre with ⟨haj,he⟩|⟨k,hk,he⟩
  · have hai : a < i := by
      by_cases hei : a=i
      · subst a; exact (hn haj he).elim
      · omega
    have hlt := hrecord 0 a hap (.inr hai)
    have : level u w a = level u w j := by rw [level, level, he]
    simp only [Int.natCast_zero,Int.zero_mul,Int.sub_zero] at hlt
    omega
  · have hlt := hrecord k a hap (.inl hk)
    have heq : level u w a = level u w j + (k:Int) * m := by
      rw [level,level,he,hd]
      cases u <;> simp [coord,diagDrift,addPoint,scalePoint,Int.mul_neg] <;> omega
    omega

def innerPhase (t : Bool) (P i : Nat) : Nat := if t then i else nextPhase P i

def rimLayer (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) : Int :=
  wall t P w + (k:Int) * sgn t

def freshIn (t : Bool) (P : Nat) (w : Nat → Bool) (k i : Nat) : Bool :=
  bounce (!t) w (rimLayer t P w k) i && decide (Drift.stableRank P w i = 0)

theorem record_rim_image (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hw : layerWidth P w = 10)
    (hi : i < P) (hr : record (!t) P m w i = true) :
    let j := innerPhase t P i
    j < P ∧ level (!t) w j = level (!t) w i ∧ (freshIn t P w 0 j ∨ freshIn t P w 2 j ∨ freshIn t P w 4 j) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd,layer_diagDrift]
  obtain ⟨ha,hd',hc,hc'⟩ := front_record_spec h (by omega : (0:Int) < m) hd
    (Int.le_of_eq hw) hi hr
  have hdir : inDir w (nextPhase P i) = outDir w i := inDir_nextPhase h.1 hi
  have hnext := layer_wordPos_nextPhase_of_layer_zero hv hi
  have hlt : nextPhase P i < P := nextPhase_lt h.pos_period
  change layer (wordPos w i) - botLayer P w ∈ frontHeights (!t) at ha
  unfold layerWidth at hw
  cases t
  · change inDir w i = .south at hd'
    have ho : outDir w i = .west := by rw [outDir,hd',hc]; rfl
    rw [ho] at hdir hnext
    have hbound : i+1 < P := by
      by_cases he : i+1=P
      · rw [nextPhase,he,Nat.mod_self] at hdir; contradiction
      · omega
    have hidx : nextPhase P i = i+1 := Nat.mod_eq_of_lt hbound
    have hp : wordPos w (nextPhase P i) = move (wordPos w i) .west := by
      rw [hidx,← ho]; rfl
    have hz : Drift.stableRank P w (nextPhase P i) = 0 :=
      first_rank_zero hm hd hr (Nat.le_of_eq hidx)
        (by rw [level,level,hp]; rfl) (by
          intro _ he
          have he' := congrArg Prod.fst (he.trans hp)
          simp [move] at he'; omega)
    have hov : outDir w (nextPhase P i) = .north := by rw [outDir,hc',hdir]; rfl
    refine ⟨hlt,by change level (!false) w (nextPhase P i) = _; rw [level,level,hp]; rfl,?_⟩
    simp [freshIn,innerPhase,bounce,colored,onLayer,hz,hc',hov,vOut,rimLayer,wall,sgn]
    simp [frontHeights] at ha
    change layer (wordPos w (nextPhase P i)) = layer (wordPos w i) + (-1) at hnext
    omega
  · change inDir w i = .east at hd'
    have ho : outDir w i = .south := by rw [outDir,hd',hc]; rfl
    have hz : Drift.stableRank P w i = 0 := first_rank_zero hm hd hr
      (by omega) rfl (by intro he; omega)
    refine ⟨hi,rfl,?_⟩
    simp [freshIn,innerPhase,bounce,colored,onLayer,hz,hc,ho,vOut,rimLayer,wall,sgn]
    simp [frontHeights] at ha
    omega

/-- Each rim has at least m rank-zero inward bounces in the first
three even depths combined. -/
theorem rank_zero_coverage (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hw : layerWidth P w = 10) :
    m ≤ counted P (freshIn t P w 0) + counted P (freshIn t P w 2) +
      counted P (freshIn t P w 4) := by
  let ys (k : Nat) := (List.range P).filter (freshIn t P w k)
  have hs : counted P (record (!t) P m w) ≤ (ys 0 ++ ys 2 ++ ys 4).length := by
    apply image_bound (innerPhase t P)
    · intro i hi hr
      obtain ⟨hj,_,hfresh⟩ := record_rim_image t h hm hd hw hi hr
      simp only [List.mem_append,ys,List.mem_filter,List.mem_range,hj,true_and]
      exact or_assoc.mpr hfresh
    · intro i hi _ j hj _ he
      cases t
      · exact UnitDiagonalMatching.succ_injective hi hj he
      · exact he
  have heq : (counted P (record (!t) P m w) : Int) = m :=
    exactly_drift_records (!t) h.pos_period (by omega : (0:Int) < m) hd
  rw [List.length_append,List.length_append] at hs
  change m ≤ (ys 0).length+(ys 2).length+(ys 4).length
  omega

/-- Rank-zero inward turns are a subset of all inward white turns. -/
theorem all_inward_coverage (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hw : layerWidth P w = 10) :
    m ≤ wallFlow t P w 0 + counted P (bounce (!t) w (rimLayer t P w 2)) +
      counted P (bounce (!t) w (rimLayer t P w 4)) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd,layer_diagDrift]
  have hle (k : Nat) : counted P (freshIn t P w k) ≤
      counted P (bounce (!t) w (rimLayer t P w k)) := by
    rw [counted_tot,counted_tot]
    apply tot_le
    intro i _
    unfold freshIn
    cases bounce (!t) w (rimLayer t P w k) i <;>
      cases decide (Drift.stableRank P w i = 0) <;> decide
  have hzero : counted P (freshIn t P w 0) ≤ wallFlow t P w 0 := by
    rw [wallFlow_zero t h hv, counted_tot,counted_tot]
    apply tot_le
    intro i _
    simp only [freshIn,rimLayer,Int.natCast_zero,Int.zero_mul,Int.add_zero,bounce,colored]
    cases onLayer w (wall t P w) i <;> simp [hit] <;> split <;> omega
  exact Nat.le_trans (rank_zero_coverage t h hm hd hw)
    (Nat.add_le_add (Nat.add_le_add hzero (hle 2)) (hle 4))

/-- On an odd layer each black phase uses one inward port, whereas
each white inward bounce uses two. Crossing balance counts the ports. -/
theorem inward_ledger (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) {k : Nat} (he : k % 2 = 0) :
    counted P (colored w (rimLayer t P w k) true) +
      2 * counted P (bounce (!t) w (rimLayer t P w k)) = 2 * wallFlow t P w k := by
  have ho : rimLayer t P w k % 2 = 1 := by
    have hb := wall_odd t h hv
    unfold rimLayer
    cases t <;> simp only [sgn,Bool.false_eq_true,↓reduceIte,Int.mul_one,Int.mul_neg] <;> omega
  have herr := odd_black_ports (!t) P w ho
  rw [show sgn (!t) = -sgn t by cases t <;> rfl,Int.neg_neg,flow_arrive t h hv] at herr
  rw [herr,Nat.two_mul]
  rfl

/-- Q_k is the crossing flow at cut depth k and B_k is the count of
black visits at layer depth k. Each side separately satisfies
2m+B₂+B₄ ≤ 2(Q₀+Q₂+Q₄). -/
theorem front_ledger (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hw : layerWidth P w = 10) :
    2*m + counted P (colored w (rimLayer t P w 2) true) +
        counted P (colored w (rimLayer t P w 4) true) ≤
      2*(wallFlow t P w 0 + wallFlow t P w 2 + wallFlow t P w 4) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd,layer_diagDrift]
  have hs := all_inward_coverage t h hm hd hw
  have h2 := inward_ledger t h hv (k:=2) (by decide)
  have h4 := inward_ledger t h hv (k:=4) (by decide)
  omega

#print axioms first_rank_zero
#print axioms record_rim_image
#print axioms rank_zero_coverage
#print axioms all_inward_coverage
#print axioms inward_ledger
#print axioms front_ledger

/-- Successive records are strictly increasing within a band of width m.
In particular two record phases cannot represent the same front residue. -/
theorem record_residue_injective {u : Bool} (hm : 0 < m)
    (hi : i < P) (hr : record u P m w i = true)
    (hj : j < P) (hs : record u P m w j = true)
    (he : level u w i % m = level u w j % m) : i = j := by
  have nonlt (a b : Nat) (ha : a < P) (hb : b < P)
      (hra : record u P m w a = true) (hrb : record u P m w b = true)
      (heq : level u w b % m = level u w a % m) (hab : a < b) : False := by
    have hinc := (cyclicRecordCheck_iff (by omega : 0 < (m:Int))).mp hrb 0 a ha (.inr hab)
    have hlim := (cyclicRecordCheck_iff (by omega : 0 < (m:Int))).mp hra 1 b hb (.inl (by omega))
    simp only [Int.natCast_zero,Int.zero_mul,Int.sub_zero] at hinc
    simp only [Int.natCast_one,Int.one_mul] at hlim
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  have h1 : ¬i<j := nonlt i j hi hj hr hs he.symm
  have h2 : ¬j<i := nonlt j i hj hi hs hr he
  omega

theorem record_in_each_residue {r : Nat} (u : Bool) (hP : 0 < P)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hr : r < m) :
    ∃ i, i < P ∧ record u P m w i = true ∧ level u w i % m = r := by
  apply Classical.byContradiction
  intro hnone
  let f := fun i => (level u w i % m).toNat
  have hnon (i : Nat) := Int.emod_nonneg (level u w i) (by omega : (m:Int) ≠ 0)
  have hbound : counted P (record u P m w) ≤ ((List.range m).erase r).length := by
    apply image_bound f
    · intro i hi ha
      have hne : f i ≠ r := by
        intro he
        have hn := hnon i
        dsimp only [f] at he
        exact hnone ⟨i,hi,ha,by omega⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr
        ((Int.toNat_lt (hnon i)).mpr (Int.emod_lt_of_pos _ (by omega))))
    · intro i hi ha j hj hb he
      have h1 := hnon i
      have h2 := hnon j
      dsimp only [f] at he
      exact record_residue_injective hm hi ha hj hb (by omega)
  have heq : (counted P (record u P m w) : Int) = m :=
    exactly_drift_records u hP (by omega : (0:Int) < m) hd
  rw [List.length_erase_of_mem (List.mem_range.mpr hr),List.length_range] at hbound
  omega

/-- The rank-zero inward ports jointly cover *every* front residue, not
merely m positions. The coordinate is x on the top and −y on the bottom. -/
theorem front_residue_coverage {r : Nat} (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (hw : layerWidth P w = 10)
    (hr : r < m) :
    ∃ j, j < P ∧ level (!t) w j % m = r ∧
      (freshIn t P w 0 j ∨ freshIn t P w 2 j ∨ freshIn t P w 4 j) := by
  obtain ⟨i,hi,hrec,he⟩ := record_in_each_residue (!t) h.pos_period hm hd hr
  obtain ⟨hj,hlev,hfresh⟩ := record_rim_image t h hm hd hw hi hrec
  exact ⟨_, hj, by rw [hlev,he], hfresh⟩

#print axioms record_residue_injective
#print axioms record_in_each_residue
#print axioms front_residue_coverage

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem standard_inward :
    [true,false].map (fun t => [0,2,4].map (fun k =>
      (List.range 104).filter (freshIn t 104 stdHighwaySE k))) =
      [[[41,59],[31],[15,25]],[[89,103],[],[17,27]]] := by decide +kernel

#print axioms standard_inward

end LangtonsAnt.WhiteBarrier.RecordCorner

