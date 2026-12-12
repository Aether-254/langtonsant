import TightFreshFront
import TwoCellDiagonalExtremal
import DualFrontCountermodel

/-!
# A computable two-front obstruction directly on one period

The cyclic record test uses the full drift and compares each phase with
the prefix and the preceding copy. No phase alignment or minimal-period
hypothesis is needed. Each surviving record must have the correct side,
relative height and first two reads. These are sound rejection tests;
passing the test does not imply consistency.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner

variable {P i : Nat} {w : Nat → Bool} {m : Int}

def level (u : Bool) (w : Nat → Bool) (i : Nat) : Int :=
  coord u (wordPos w i)

def record (u : Bool) (P : Nat) (m : Int) (w : Nat → Bool) (i : Nat) : Bool :=
  cyclicRecordCheck P (level u w) m i

def frontHeights (u : Bool) : List Int := if u then [1,3,5] else [6,8,10]

def frontTestAt (u : Bool) (P : Nat) (m : Int) (w : Nat → Bool) (i : Nat) : Bool :=
  !(record u P m w i) ||
   (decide (weight (wordPos w i) - botLayer P w ∈ frontHeights u) &&
    decide (inDir w i = arrival u) && !w i && !w (nextPhase P i))

def frontTest (P : Nat) (m : Int) (w : Nat → Bool) : Bool :=
  [false,true].all fun u => (List.range P).all (frontTestAt u P m w)

private theorem std_trace (h : ConsistentWord P w) (hd : wordDrift P w = (m,-m))
    (k : Nat) (hi : i < P) (u : Bool) :
    let st := run (wordRealization P w) (P*k+i)
    coord u st.pos = level u w i + ((2*P+k : Nat) : Int)*m ∧
    weight st.pos = weight (wordPos w i) ∧ st.dir = inDir w i := by
  simp only [h.realization_run h.pos_period,← Nat.add_assoc,← Nat.mul_add, prescribedState]
  have hp : wordPos (repeatWord P w) i = wordPos w i :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_pos_blocks h.1,hp,hd]
  refine ⟨?_,?_,?_⟩
  · cases u <;> simp [level,coord,addPoint,scalePoint,Int.mul_neg] <;> omega
  · simp [weight,addPoint,scalePoint,Int.mul_neg]; omega
  · have he (q : Nat) : (wordTrace (repeatWord P w) (P*q+i)).2 = inDir w i := by
      induction q with
      | zero =>
        rw [Nat.mul_zero,Nat.zero_add,repeatWord_trace w (Nat.le_of_lt hi)]
        rfl
      | succ q ih =>
        rw [Nat.mul_succ,show P*q+P+i = P*q+i+P by omega, repeatWord_trace_period h.1]
        exact ih
    exact he _

private theorem front_strip (h : ConsistentWord P w) (hd : wordDrift P w = (m,-m))
    (hw : layerWidth P w ≤ 10) (j : Nat) :
    botLayer P w ≤ weight (run (wordRealization P w) j).pos ∧
      weight (run (wordRealization P w) j).pos ≤ botLayer P w+10 := by
  have hi := Nat.mod_lt j h.pos_period
  have hh := (std_trace h hd (j/P) hi false).2.1
  rw [Nat.div_add_mod] at hh
  have h1 := botLayer_le_layer (w:=w) hi
  have h2 := layer_le_topLayer (w:=w) hi
  unfold layer at h1 h2
  unfold layerWidth at hw
  omega

/-- The phase is a strict record at every nonnegative repetition in
the canonical finite-board realization. -/
theorem record_first {u : Bool} (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = (m,-m)) (hi : i < P)
    (hr : record u P m w i = true) (k : Nat) :
    First (wordRealization P w) u (level u w i + ((2*P+k : Nat) : Int)*m) (P*k+i) := by
  refine ⟨(std_trace h hd k hi u).1,?_⟩
  intro t ht
  have hmod := Nat.mod_lt t h.pos_period
  have hlevel := (std_trace h hd (t/P) hmod u).1
  rw [Nat.div_add_mod] at hlevel
  have hdiv := Nat.div_add_mod t P
  have hk : t/P ≤ k := by
    by_cases hgt : k < t/P
    · have hmul := Nat.mul_le_mul_left P hgt
      rw [Nat.mul_succ] at hmul
      omega
    · omega
  have hprev : 0 < k-t/P ∨ t%P < i := by
    by_cases hlt : t/P < k
    · exact Or.inl (by omega)
    · have he : t/P = k := by omega
      rw [he] at hdiv
      omega
  have he := (cyclicRecordCheck_iff hm).mp hr (k-t/P) (t%P) hmod hprev
  rw [Int.natCast_sub hk,Int.sub_mul] at he
  simp only [Int.natCast_add,Int.add_mul] at hlevel ⊢
  omega

theorem front_record_spec {u : Bool} (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = (m,-m)) (hw : layerWidth P w ≤ 10)
    (hi : i < P) (hr : record u P m w i = true) :
    weight (wordPos w i) - botLayer P w ∈ frontHeights u ∧
    inDir w i = arrival u ∧ w i = false ∧ w (nextPhase P i) = false := by
  obtain ⟨A,hA⟩ := tight_front_ports _ (wordRealization_finite P w) (botLayer P w)
    (front_strip h hd hw)
  let k := (A-level u w i).toNat
  have hmul := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ m by omega)
    (show (0:Int) ≤ ((2*P+k:Nat):Int) by omega)
  rw [Int.mul_one] at hmul
  have hbound : A ≤ level u w i + ((2*P+k:Nat):Int)*m := by dsimp [k] at *; omega
  obtain ⟨hport,hd',hw0,hw1,_⟩ := hA u _ hbound _ (record_first h hm hd hi hr k)
  obtain ⟨_,hw',hdir⟩ := std_trace h hd k hi u
  rw [hw'] at hport
  rw [hdir] at hd'
  rw [h.realization_reads h.pos_period,Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at hw0
  rw [h.realization_reads h.pos_period,Nat.add_assoc,Nat.mul_add_mod] at hw1
  refine ⟨?_,hd',hw0,hw1⟩
  cases u <;> simpa [FrontPort,frontHeights] using hport

theorem front_test_sound (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = (m,-m)) (hw : layerWidth P w ≤ 10) :
    frontTest P m w = true := by
  unfold frontTest
  apply List.all_eq_true.mpr
  intro u _
  apply List.all_eq_true.mpr
  intro i hi
  cases hr : record u P m w i
  · simp [frontTestAt,hr]
  · obtain ⟨hl,hd',hw0,hw1⟩ := front_record_spec h hm hd hw (List.mem_range.mp hi) hr
    simp [frontTestAt,hr,hl,hd',hw0,hw1]

#print axioms record_first
#print axioms front_record_spec
#print axioms front_test_sound


/-- A prefix running maximum with an initial lower bound. -/
private def peak (z : Int) (L : Nat → Int) : Nat → Int
  | 0 => z
  | n+1 => max (peak z L n) (L n)

private theorem peak_le (z : Int) (L : Nat → Int) (n : Nat) (v : Int) :
    peak z L n ≤ v ↔ z ≤ v ∧ ∀ j, j < n → L j ≤ v := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak,Int.max_le,ih]
    constructor
    · intro h
      refine ⟨h.1.1,?_⟩
      intro j hj
      by_cases hj' : j < n
      · exact h.1.2 j hj'
      · rw [show j=n by omega]
        exact h.2
    · intro h
      exact ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2 n (by omega)⟩

private theorem before_record {L : Nat → Int} (hm : 0 < m) (hi : i < P) :
    cyclicRecordCheck P L m i = true ↔
      peak (peak (L 0) L P - m) L i < L i := by
  simp only [cyclicRecordCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  rw [show peak (peak (L 0) L P - m) L i < L i ↔
        peak (peak (L 0) L P - m) L i ≤ L i - 1 by omega,peak_le]
  constructor
  · intro hr
    have hbound (j : Nat) (hj : j < P) : L j ≤ L i-1+m := by
      have h := hr j hj
      split at h <;> omega
    have hp : peak (L 0) L P ≤ L i-1+m :=
      (peak_le _ _ _ _).mpr ⟨hbound 0 (by omega),hbound⟩
    refine ⟨by omega,?_⟩
    intro j hj
    have := hr j (by omega)
    rw [ite_eq_left hj] at this
    omega
  · intro h j hj
    have hle := ((peak_le (L 0) L P _).mp (Int.le_refl _)).2 j hj
    split
    · rename_i hji
      have := h.2 j hji
      omega
    · omega

private theorem level_step (u : Bool) (w : Nat → Bool) (j : Nat) :
    level u w (j+1) ≤ level u w j + 1 := by
  have he : wordPos w (j+1) = move (wordPos w j) (inDir w (j+1)) := rfl
  rw [level,level,he]
  cases u <;> cases inDir w (j+1) <;> simp [coord,move] <;> omega

/-- Exactly m cyclic records on each front. This counting statement is
geometric and does not assume consistency or confinement. -/
theorem exactly_drift_records (u : Bool) (hP : 0 < P)
    (hm : 0 < m) (hd : wordDrift P w = (m,-m)) :
    (((List.range P).filter (record u P m w)).length : Int) = m := by
  let L := level u w
  let M := peak (L 0) L P
  let z := M-m
  have hmax : ∀ j, j < P → L j ≤ M :=
    ((peak_le (L 0) L P M).mp (Int.le_refl _)).2
  have hperiod : L P = L 0 + m := by
    change coord u (wordDrift P w) = coord u (0,0) + m
    rw [hd]
    cases u <;> simp [coord]
  have hstep (i : Nat) : L i ≤ peak z L i + 1 := by
    cases i with
    | zero =>
      have he := level_step u w (P-1)
      change L (P-1+1) ≤ L (P-1)+1 at he
      rw [Nat.sub_add_cancel hP] at he
      have := hmax (P-1) (by omega)
      change L 0 ≤ z+1
      dsimp only [z]
      omega
    | succ i =>
      have he : L (i+1) ≤ L i + 1 := level_step u w _
      have ha := ((peak_le z L (i+1) _).mp (Int.le_refl _)).2 i (by omega)
      omega
  have hp : peak z L P = M := by
    have hle : peak z L P ≤ M :=
      (peak_le z L P _).mpr ⟨by dsimp [z]; omega,hmax⟩
    have hq := ((peak_le z L P _).mp (Int.le_refl _)).2
    have hge : M ≤ peak z L P :=
      (peak_le (L 0) L P _).mpr ⟨hq 0 hP,hq⟩
    omega
  have count (n : Nat) (hn : n ≤ P) :
      (((List.range n).filter (record u P m w)).length : Int)+z = peak z L n := by
    induction n with
    | zero => simp [peak]
    | succ n ih =>
      specialize ih (by omega)
      have he : record u P m w n = true ↔ peak z L n < L n :=
        before_record (L:=L) hm hn
      have hb := hstep n
      rw [List.range_succ,List.filter_append,List.length_append,peak]
      cases hq : record u P m w n
      · have hl : L n ≤ peak z L n := by
          by_cases hh : peak z L n < L n
          · rw [he.mpr hh] at hq; contradiction
          · omega
        rw [Int.max_eq_left hl]
        simp [hq,ih]
      · have hl := he.mp hq
        rw [Int.max_eq_right (by omega)]
        simp only [List.filter_cons,hq,↓reduceIte,List.filter_nil,
          List.length_cons,List.length_nil]
        omega
  have := count P (Nat.le_refl _)
  rw [hp] at this
  dsimp only [z] at this
  omega

#print axioms exactly_drift_records

open TwoCellDiagonal in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem standard_fronts :
    (List.range 104).filter (record false 104 2 stdHighwaySE) = [31,41] ∧
    (List.range 104).filter (record true 104 2 stdHighwaySE) = [88,102] ∧
    [31,41,88,102].map (fun i => weight (wordPos stdHighwaySE i) - botLayer 104 stdHighwaySE)
      = [8,10,1,1] ∧
    frontTest 104 2 stdHighwaySE = true := by decide +kernel

#print axioms standard_fronts

end LangtonsAnt.WhiteBarrier.RecordCorner
