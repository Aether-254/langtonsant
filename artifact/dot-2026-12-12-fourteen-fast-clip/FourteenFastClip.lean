import FourteenShift

/-! An implementation of projected corner transfers using only three
small retained-mask cases and six two-bit visible lanes. -/
namespace LangtonsAnt.Fourteen.Corner

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem project_split (high : Bool) (d b m : Nat) :
    project high d b m = project high d 0 m ||| project high d b 0 := by
  by_cases hd : d=0
  · simp [project,hd]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [project,ite_eq_right hd,Nat.testBit_or,pack_bit]
  by_cases hi : i<12
  · simp only [ite_eq_left hi]
    by_cases hx : (cell high i).1 + (d:Int) < (cell high i).2 - (d:Int)
    · simp [hx,Nat.zero_testBit]
    · simp [hx,Nat.zero_testBit]
  · simp [hi]

def retained (d m : Nat) : Nat :=
  if d=0 then m else
  if d=1 then ((m &&& 3) <<< 2) ||| ((m &&& 60) <<< 4) else
  if d=2 then (m &&& 3) <<< 6 else 0

private theorem small_index (high : Bool) (i : Fin 12) (d : Fin 2)
    (h : (cell high i.val).1+(d.val+1:Nat) < (cell high i.val).2-(d.val+1:Nat)) :
    index high ((cell high i.val).1+(d.val+1:Nat)) ((cell high i.val).2-(d.val+1:Nat))<6 := by
  have hv (side : Bool) : ∀ i : Fin 12, ∀ d : Fin 2,
    (cell side i.val).1+(d.val+1:Nat) < (cell side i.val).2-(d.val+1:Nat) →
    index side ((cell side i.val).1+(d.val+1:Nat)) ((cell side i.val).2-(d.val+1:Nat))<6 := by
    cases side <;> decide +kernel
  exact hv high i d h

private theorem gap_at_most_six (high : Bool) (i : Fin 12) :
    (cell high i.val).2-(cell high i.val).1≤6 := by
  have h (s : Bool) : ∀ i : Fin 12, (cell s i.val).2-(cell s i.val).1≤6 := by
    cases s <;> decide +kernel
  exact h high i

private theorem retained_project_mod (high : Bool) (m : Nat) (d : Fin 2) :
    project high (d.val+1) 0 m = project high (d.val+1) 0 (m%64) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [project,show d.val+1≠0 by omega,ite_false,pack_bit]
  by_cases hi : i<12
  · simp only [ite_eq_left hi]
    by_cases h : (cell high i).1+((d.val+1:Nat):Int) < (cell high i).2-((d.val+1:Nat):Int)
    · simp only [ite_eq_left h]
      rw [show 64=(2:Nat)^6 by decide,Nat.testBit_mod_two_pow]
      have hf := small_index high ⟨i,hi⟩ d h
      rw [decide_eq_true hf,Bool.true_and]
    · simp only [ite_eq_right h,Nat.zero_testBit]
  · simp [hi]

private theorem and_mod_small (x b : Nat) (hb : b<64) :
    x &&& b = (x%64) &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,show 64=(2:Nat)^6 by decide,Nat.testBit_mod_two_pow]
  by_cases hi : i<6
  · simp [hi]
  · have hh := Nat.testBit_lt_two_pow (show b<2^i from
      Nat.lt_of_lt_of_le (show b<2^6 from hb) (Nat.pow_le_pow_right (by decide) (by omega : 6≤i)))
    simp [hh]

theorem project_retained (high : Bool) (d m : Nat) :
    project high d 0 m = retained d m := by
  by_cases hd : d=0
  · simp [project,retained,hd]
  by_cases hlt : d≤2
  · have h : ∀ b : Fin 64, ∀ i : Fin 2,
        project high (i.val+1) 0 b.val = retained (i.val+1) b.val := by
      cases high <;> decide +kernel
    have hD : ∃ i : Fin 2,d=i.val+1 := by
      refine ⟨⟨d-1,by omega⟩,?_⟩
      change d=d-1+1
      omega
    obtain ⟨i,rfl⟩ := hD
    have hn : m%64<64 := Nat.mod_lt _ (by decide)
    rw [retained_project_mod high m i,h ⟨m%64,hn⟩ i]
    simp only [retained,ite_eq_right (show i.val+1≠0 by omega)]
    rw [←and_mod_small m 3 (by decide),←and_mod_small m 60 (by decide)]
  · have hF : retained d m=0 := by simp [retained,hd,show d≠1 by omega,show d≠2 by omega]
    rw [hF]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [project,ite_eq_right hd,pack_bit,Nat.zero_testBit]
    by_cases hi : i<12
    · rw [ite_eq_left hi]
      have hgap := gap_at_most_six high ⟨i,hi⟩
      have hn : ¬ (cell high i).1+(d:Int)<(cell high i).2-(d:Int) := by
        change (cell high i).2-(cell high i).1≤6 at hgap
        omega
      simp [hn]
    · simp [hi]

/-- One lane reads two adjacent bits of the source. The upper corner
enumerates them in the opposite order. -/
def twoBitLane (reverse : Bool) (d b offset h start : Nat) : Nat :=
  if offset≤d then
    let y := b >>> (15*(d-offset)+h)
    let v := if reverse then ((y &&& 1) <<< 1) ||| ((y >>> 1) &&& 1) else y &&& 3
    v <<< start
  else 0

def fastClip (high : Bool) (d b : Nat) : Nat :=
  twoBitLane high d b 1 (if high then 13 else 0) 0 |||
  twoBitLane high d b 2 (if high then 13 else 0) 2 |||
  twoBitLane high d b 1 (if high then 11 else 2) 4 |||
  twoBitLane high d b 3 (if high then 13 else 0) 6 |||
  twoBitLane high d b 2 (if high then 11 else 2) 8 |||
  twoBitLane high d b 1 (if high then 9 else 4) 10

private theorem low_two_bit (a j : Nat) :
    (a &&& 3).testBit j = (decide (j<2) && a.testBit j) := by
  rw [Nat.testBit_and]
  by_cases hj : j<2
  · have h : j=0 ∨ j=1 := by omega
    rcases h with e|e
    · subst j; simp
    · subst j
      have h3 : (3:Nat).testBit 1=true := by decide
      simp [h3]
  · have hf : (3:Nat).testBit j=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj,hf]

private theorem reversed_two_bit (a j : Nat) :
    (((a &&& 1) <<< 1) ||| ((a >>> 1) &&& 1)).testBit j =
      (decide (j<2) && a.testBit (1-j)) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hj : j<2
  · rcases (show j=0 ∨ j=1 by omega) with e|e
    · subst j; simp
    · subst j
      have h1 : (1:Nat).testBit 1=false := by decide
      simp [h1]
  · have h0 : (1:Nat).testBit j=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h1 : (1:Nat).testBit (j-1)=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj,h0,h1]

theorem lane_bit (reverse : Bool) (d b off h start i : Nat) :
    (twoBitLane reverse d b off h start).testBit i =
      if off≤d ∧ start≤i ∧ i<start+2 then
        b.testBit (15*(d-off)+h+(if reverse then 1-(i-start) else i-start))
      else false := by
  by_cases hd : off≤d
  · rw [twoBitLane,ite_eq_left hd,Nat.testBit_shiftLeft]
    cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,low_two_bit,reversed_two_bit,
      Nat.testBit_shiftRight]
    all_goals
      by_cases hi : start≤i ∧ i<start+2
      · have hj : i-start<2 := by omega
        simp [hd,hi,hj]
      · by_cases hn : start≤i
        · have hf : ¬i-start<2 := by omega
          have hj : ¬i<start+2 := by omega
          simp [hd,hn,hj,hf]
        · simp [hd,hn]
  · simp [twoBitLane,hd]

private def sourceOffset (i : Nat) : Nat :=
  ([1,1,2,2,1,1,3,3,2,2,1,1] : List Nat).getD i 0

private def sourceHeight (high : Bool) (i : Nat) : Nat :=
  if high then ([14,13,14,13,12,11,14,13,12,11,10,9] : List Nat).getD i 0
  else ([0,1,0,1,2,3,0,1,2,3,4,5] : List Nat).getD i 0

private def clipBit (high : Bool) (d b i : Nat) : Bool :=
  if sourceOffset i≤d then b.testBit (15*(d-sourceOffset i)+sourceHeight high i)
  else false

private theorem source_table (high : Bool) (i : Fin 12) :
    (cell high i.val).1-(cell high i.val).2 =
      ((i.val%2:Nat):Int)-2*(sourceOffset i.val:Int) ∧
    (cell high i.val).1+(cell high i.val).2 =
      (sourceHeight high i.val:Int) := by
  have h (s : Bool) : ∀ i : Fin 12,
    (cell s i.val).1-(cell s i.val).2 =
      ((i.val%2:Nat):Int)-2*(sourceOffset i.val:Int) ∧
    (cell s i.val).1+(cell s i.val).2 =
      (sourceHeight s i.val:Int) := by
    cases s <;> decide +kernel
  exact h high i

private theorem project_clip_bit (high : Bool) (d b i : Nat)
    (hd : d≠0) (hi : i<12) :
    (project high d b 0).testBit i = clipBit high d b i := by
  rw [project,ite_eq_right hd,pack_bit,ite_eq_left hi]
  obtain ⟨ha,hb⟩ := source_table high ⟨i,hi⟩
  change (cell high i).1-(cell high i).2=((i%2:Nat):Int)-2*(sourceOffset i:Int) at ha
  change (cell high i).1+(cell high i).2=(sourceHeight high i:Int) at hb
  change (if (cell high i).1+(d:Int)< (cell high i).2-(d:Int) then
    (0:Nat).testBit _ else b.testBit _) = clipBit high d b i
  by_cases h0 : sourceOffset i≤d
  · unfold clipBit
    rw [ite_eq_left h0,ite_eq_right (by omega)]
    congr 1
    have hL : (((cell high i).1+(d:Int)-((cell high i).2-(d:Int))).toNat/2)=
        d-sourceOffset i := by omega
    have hH : ((cell high i).1+(d:Int)+((cell high i).2-(d:Int))).toNat=
        sourceHeight high i := by omega
    rw [hL,hH]
  · unfold clipBit
    rw [ite_eq_right h0,ite_eq_left (by omega),Nat.zero_testBit]

private theorem fastClip_bit (high : Bool) (d b i : Nat) (hi : i<12) :
    (fastClip high d b).testBit i=clipBit high d b i := by
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  simp only [fastClip,Nat.testBit_or,lane_bit]
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases high <;> simp [clipBit,sourceOffset,sourceHeight,Nat.add_assoc]

theorem fastClip_eq_project (high : Bool) (d b : Nat) :
    fastClip high d b = project high d b 0 := by
  by_cases hd : d=0
  · subst d
    simp [fastClip,twoBitLane,project]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<12
  · rw [fastClip_bit _ _ _ _ hi,project_clip_bit _ _ _ _ hd hi]
  · rw [project,ite_eq_right hd,pack_bit,ite_eq_right hi]
    simp [fastClip,Nat.testBit_or,lane_bit,hi,show ¬i<2 by omega,show ¬i<4 by omega,
      show ¬i<6 by omega,show ¬i<8 by omega,show ¬i<10 by omega]

theorem fast_project (high : Bool) (d b m : Nat) :
    project high d b m = retained d m ||| fastClip high d b := by
  rw [project_split,project_retained,fastClip_eq_project]

#print axioms project_split
#print axioms project_retained
#print axioms fastClip_eq_project
#print axioms fast_project
end LangtonsAnt.Fourteen.Corner
