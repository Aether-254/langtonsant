import MeanLetters

/-! Mean code length from the per-depth motif bounds. -/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 S120.Incidence DiagonalMultipleLanes TwoCellDiagonal EastExcursionReplay

variable {P m q i j e r : Nat} {s : State} {B X : Int}

def stamp (P q : Nat) (w : Nat → Bool) (r : Nat) :=
  eastAt w (botLayer P w + reflectOdd q r)

def units (P q : Nat) (w : Nat → Bool) (es : List Nat) (r : Nat) :=
  ((es.map (· % P)).filter (stamp P q w r)).length * (q-r)

def alphabetCost (q : Nat) := tot q (fun r => Motif.envelope r * (q-r))

theorem Frame.stamp_cap (f : Frame s m P q) (hr : r < q) :
    counted P (stamp P q (readColor s) r) ≤ Motif.envelope r * m := by
  let w := readColor s
  have hv : layer (wordDrift P w) = 0 := by rw [f.drift, layer_diagDrift]
  let j := reflectOdd q r
  have hj : j < 2*q := by unfold j reflectOdd; split <;> omega
  have hle : counted P (stamp P q w r) ≤ wallFlow false P w j := by
    unfold wallFlow flow
    simp only [wall, Bool.false_eq_true, ite_false, sgn, Int.mul_one]
    rw [counted_tot, counted_tot]
    apply tot_le
    intro i _
    change hit (eastAt w (botLayer P w + j) i) ≤ _
    cases he : S120.east w i
    · simp [eastAt, he, hit]
    · have hd : outDir w i = .east := of_decide_eq_true he
      simp [eastAt, leave, he, hd, layerDelta]
  refine Nat.le_trans hle ?_
  by_cases hp : r%2 = 1
  · rw [show j = r by simp [j, reflectOdd, hp]]
    exact Motif.flow_cap false f.consistent f.positive f.drift r
  · have hmir : 2*q-1-j = r := by simp only [j, reflectOdd, ite_eq_right hp]; omega
    rw [wallFlow_eq_opposite hv f.span hj, hmir]
    exact Motif.flow_cap true f.consistent f.positive f.drift r

theorem Frame.letter_paid (f : Frame s m P q) (he : Crossing X s e) :
    (letter (botLayer P (readColor s)) q (height s e)).length ≤
    tot q (fun r => hit (stamp P q (readColor s) r (e%P)) * (q-r)) := by
  let B := botLayer P (readColor s)
  let j := index B (height s e)
  let r := nearEdge q j
  obtain ⟨hl, hj, ho⟩ := f.legal_crossing he
  obtain ⟨hr, hmir⟩ := reflect_near hj ho
  obtain ⟨ha, hb⟩ := f.cross_phase he
  have hp : stamp P q (readColor s) r (e%P) = true := by
    have hx : layer (wordPos (readColor s) (e%P)) = B + j := by
      dsimp [j, B, index]; omega
    change eastAt (readColor s) (B + reflectOdd q r) (e%P) = true
    rw [show reflectOdd q r = j from hmir]
    simp [eastAt, onLayer, hx, ha]
  refine Nat.le_trans (m := hit (stamp P q (readColor s) r (e%P)) * (q-r)) ?_
    (le_tot (f := fun r => hit (stamp P q (readColor s) r (e%P)) * (q-r)) hr)
  rw [hp]
  simp only [letter, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, hit, ite_true, Nat.one_mul, ones]
  change q-1-r+(0+1) ≤ q-r
  have hh : r < q := hr
  omega

theorem units_cons (P q : Nat) (w : Nat → Bool) (e : Nat) (es : List Nat) :
    tot q (units P q w (e::es)) =
    tot q (fun r => hit (stamp P q w r (e%P)) * (q-r)) + tot q (units P q w es) := by
  rw [tot_add]
  apply tot_eq
  intro r _
  cases hs : stamp P q w r (e%P) <;> simp [units, hit, hs, Nat.add_mul, Nat.add_comm]

theorem Frame.code_paid (f : Frame s m P q) (es : List Nat)
    (he : ∀ e ∈ es, ∃ X, Crossing X s e) :
    (encode (botLayer P (readColor s)) q (es.map (height s))).length ≤
      tot q (units P q (readColor s) es) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨_, ha⟩ := he e (by simp)
    rw [List.map_cons, encode, List.flatMap_cons, List.length_append, units_cons]
    exact Nat.add_le_add (f.letter_paid ha) (ih (fun x hx => he x (by simp [hx])))

theorem Frame.code_bound (f : Frame s m P q) (es : List Nat)
    (he : ∀ e ∈ es, ∃ X, Crossing X s e) (hn : (es.map (· % P)).Nodup) :
    (encode (botLayer P (readColor s)) q (es.map (height s))).length ≤ m * alphabetCost q := by
  refine Nat.le_trans (f.code_paid es he) ?_
  rw [alphabetCost, tot_mul]
  apply tot_le
  intro r hr
  let a := stamp P q (readColor s) r
  have hl : ((es.map (· % P)).filter a).length ≤ counted P a := by
    apply (List.filter_sublist.nodup hn).length_le_of_subset
    intro i hi
    obtain ⟨hi, ha⟩ := List.mem_filter.mp hi
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt e f.period), ha⟩
  rw [← Nat.mul_assoc, Nat.mul_comm m]
  exact Nat.mul_le_mul_right (q-r) (Nat.le_trans hl (f.stamp_cap hr))

end LangtonsAnt.DiagonalStrip.Mean
