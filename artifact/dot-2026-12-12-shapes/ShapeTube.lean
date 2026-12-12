import ShapeStandard

/-! Exact fixed-normal, fixed-width decision. For unequal positive
coefficients even a single accepted word is a finite-support
counterexample to the standard highway conjecture. -/

namespace LangtonsAnt.Oblique.Test

variable {s : State} {a b W : Nat}

theorem linear_delta (a b : Nat) (p q : Point) :
    linear a b (subPoint p q) = linear a b p - linear a b q := by
  simp only [linear,subPoint,Int.mul_sub]
  omega

theorem linear_offset (a b : Nat) (p v : Point) (k : Nat) :
    linear a b (offset p v k) = linear a b p + (k:Int)*linear a b v := by
  simp only [linear,offset,addPoint,scalePoint,Int.mul_add,
    Int.mul_left_comm (a:Int) (k:Int), Int.mul_left_comm (b:Int) (k:Int)]
  omega

def tube (a b W : Nat) : Shape where
  pair p := decide ((linear a b p).natAbs ≤ W)
  allowed v := decide (linear a b v = 0)
  symmetric p := by
    have he : linear a b (negPoint p) = -linear a b p := by
      simp only [linear,negPoint,Int.mul_neg]
      omega
    rw [he,Int.natAbs_neg]
  far z v k _ _ hv hp := by
    have he := of_decide_eq_true hv
    rw [linear_offset,he,Int.mul_zero,Int.add_zero]
    exact hp

theorem fits_tube :
    Fits (tube a b W) s ↔ ∃ B, Tube s 0 a b B W := by
  have he (i j : Nat) :
      (tube a b W).pair (delta s i j) = true ↔
      (linear a b (run s j).pos - linear a b (run s i).pos).natAbs ≤ W := by
    simp only [tube,delta,linear_delta,decide_eq_true_eq]
  constructor
  · intro h
    let L := fun i => linear a b (run s i).pos
    let p := fun n : Nat => ∃ i, L 0 = L i + n
    have hz : p 0 := ⟨0,by simp⟩
    have hb (n : Nat) (hn : p n) : n ≤ W := by
      obtain ⟨i,hi⟩ := hn
      have hh : (L 0 - L i).natAbs ≤ W := (he _ _).mp (h i 0)
      omega
    obtain ⟨m,⟨i,hi⟩,hm⟩ := attained_max p W hz hb
    refine ⟨L i,?_⟩
    intro j _
    change L i ≤ L j ∧ L j ≤ L i + W
    have hh : (L j - L i).natAbs ≤ W := (he _ _).mp (h i j)
    by_cases hl : L j ≤ L 0
    · have ha := hm (L 0 - L j).toNat ⟨j,by omega⟩
      omega
    · omega
  · rintro ⟨B,h⟩ i j
    have hi := h i (by omega)
    have hj := h j (by omega)
    exact (he _ _).mpr (by omega)

def tubeCap (a b W : Nat) := periodCap (skip a b) (W / stepSize a b)

theorem pump_tube (ha : 0 < a) (hb : 0 < b) (W : Nat) :
    canPump (tube a b W) (tubeCap a b W) := by
  intro s hf h
  obtain ⟨B,hs⟩ := fits_tube.mp h
  obtain ⟨t,P,m,n,hp,_,hz,⟨hd,hc⟩,hh,_⟩ := hs.effective ha hb hf
  exact ⟨t,P,(m,n),hp,Nat.le_trans hc (Nat.mul_le_mul_right _ hd),hh,decide_eq_true hz⟩

theorem tube_exists_iff (ha : 0 < a) (hb : 0 < b) (W : Nat) :
    inhabited (tube a b W) (tubeCap a b W) = true ↔
    ∃ s : State, FiniteSupport s.board ∧ ∃ T B, Tube s T a b B W := by
  rw [inhabited_iff (pump_tube ha hb W)]
  constructor
  · rintro ⟨s,hf,hs⟩
    exact ⟨s,hf,0,fits_tube.mp hs⟩
  · rintro ⟨s,hf,T,B,hs⟩
    refine ⟨run s T,finiteSupport_run s hf T,fits_tube.mpr ⟨B,?_⟩⟩
    intro i _
    rw [← run_add]
    exact hs _ (by omega)

theorem tube_classify_iff (ha : 0 < a) (hb : 0 < b) (W : Nat) :
    classify (tube a b W) (tubeCap a b W) = true ↔
    ∀ s : State, FiniteSupport s.board → (∃ T B, Tube s T a b B W) → EventuallyStandard s := by
  rw [classify_suffix_iff (pump_tube ha hb W)]
  constructor
  · rintro h s hf ⟨T,B,hs⟩
    apply h s hf
    refine ⟨T,fits_tube.mpr ⟨B,?_⟩⟩
    intro i _
    rw [← run_add]
    exact hs _ (by omega)
  · rintro h s hf ⟨T,hs⟩
    obtain ⟨B,ht⟩ := fits_tube.mp hs
    apply h s hf
    refine ⟨T,B,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.le.dest hi
    rw [run_add]
    exact ht _ (by omega)

theorem not_standard_of_unequal {T : Nat} {B : Int} (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : ¬ EventuallyStandard s := by
  rintro ⟨t,⟨m,n⟩,hd,hh⟩
  have he := h.tangent hh.1
  change (a:Int)*m+(b:Int)*n=0 at he
  change (m = 2 ∨ m = -2) ∧ (n = 2 ∨ n = -2) at hd
  rcases hd with ⟨rfl | rfl,rfl | rfl⟩ <;> omega

theorem unequal_counterexample (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h : inhabited (tube a b W) (tubeCap a b W) = true) :
    ∃ s : State, FiniteSupport s.board ∧ ¬ EventuallyStandard s := by
  obtain ⟨s,hf,_,_,hs⟩ := (tube_exists_iff ha hb W).mp h
  exact ⟨s,hf,not_standard_of_unequal hs ha hb hne⟩

end LangtonsAnt.Oblique.Test
