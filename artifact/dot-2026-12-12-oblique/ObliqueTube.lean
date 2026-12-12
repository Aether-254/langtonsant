import ObliqueTail

/-! Specialization to strict oblique strips. An integer normal (a,b)
may be scaled arbitrarily, without changing the geometric conclusion. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip

variable {s : State} {a b k r W t T P : Nat} {B m n : Int}

def linear (a b : Nat) (p : Point) : Int := (a:Int) * p.1 + (b:Int) * p.2

def Tube (s : State) (T a b : Nat) (B : Int) (W : Nat) :=
  ∀ i, T ≤ i → B ≤ linear a b (run s i).pos ∧ linear a b (run s i).pos ≤ B+W

theorem cost_le_linear (ha : k*(r+1) ≤ a) (hb : k ≤ b) {p q : Point} (hn : NE p q) :
    (k:Int) * (cost r q - cost r p) ≤ linear a b q - linear a b p := by
  have hx := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ha)
    (show 0 ≤ q.1 - p.1 by have := hn.1; omega)
  have hy := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hb)
    (show 0 ≤ q.2 - p.2 by have := hn.2; omega)
  rw [Int.natCast_mul, Int.natCast_succ, Int.mul_sub, Int.mul_sub] at hx
  simp only [Int.mul_add] at hx
  rw [Int.mul_sub, Int.mul_sub] at hy
  simp only [cost, linear, Int.mul_sub, Int.mul_add, ← Int.mul_assoc]
  omega

theorem Tube.cone (h : Tube s T a b B W) (hk : 0 < k) (ha : k*(r+1) ≤ a) (hb : k ≤ b) :
    Cone (run s T) r (W/k) := by
  intro p q hp hq hn
  have he := cost_le_linear ha hb hn
  have hl := cost_mono r hn
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  have hi := (h (T+i) (by omega)).1
  have hj := (h (T+j) (by omega)).2
  rw [run_add] at hi hj
  let d := cost r (run (run s T) j).pos - cost r (run (run s T) i).pos
  have hd : 0 ≤ d := by unfold d; omega
  have hh : d.toNat ≤ W/k := by
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, Int.toNat_of_nonneg hd]
    unfold d
    omega
  unfold d at hh
  omega

theorem linear_blocks (h : HighwayFrom s t P (m,n)) (a b k : Nat) :
    linear a b (run s (t+P*k)).pos =
      linear a b (run s t).pos + (k:Int) * linear a b (m,n) := by
  rw [blocks_pos h]
  simp only [linear, Int.mul_add, Int.mul_left_comm (a:Int) (k:Int),
    Int.mul_left_comm (b:Int) (k:Int)]
  omega

/-- The translation found by replay lies exactly in the prescribed
direction. A small nonzero transverse drift is not an alternative. -/
theorem Tube.tangent (h : Tube s T a b B W) (hh : HighwayFrom s t P (m,n)) :
    linear a b (m,n) = 0 := by
  have hh' : HighwayFrom s (t+T) P (m,n) := fun i hi => hh i (by omega)
  have hs := h (t+T) (by omega)
  have he := h (t+T+P*(W+1)) (by omega)
  rw [linear_blocks hh'] at he
  let d := linear a b (m,n)
  have hd : - (W:Int) ≤ ↑(W+1 : Nat) * d ∧ ↑(W+1 : Nat) * d ≤ W := by unfold d; omega
  change d = 0
  by_cases hl : 1 ≤ d
  · have hp := Int.mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg (W+1))
    rw [Int.mul_one] at hp
    omega
  by_cases hr : d ≤ -1
  · have hn := Int.mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg (W+1))
    rw [Int.mul_neg, Int.mul_one] at hn
    omega
  omega

def stepSize (a b : Nat) := min a b

def skip (a b : Nat) := a / stepSize a b - 1

theorem scale_positive (ha : 0 < a) (hb : 0 < b) : 0 < stepSize a b := by
  unfold stepSize
  omega

theorem scale_left (ha : 0 < a) (hb : 0 < b) : stepSize a b * (skip a b + 1) ≤ a := by
  have hk := scale_positive ha hb
  have hc : 1 ≤ a / stepSize a b := (Nat.le_div_iff_mul_le hk).mpr
    (by rw [Nat.one_mul]; exact Nat.min_le_left _ _)
  rw [skip, Nat.sub_add_cancel hc, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hk).mp (Nat.le_refl _)

theorem Tube.normalized (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b) :
    Cone (run s T) (skip a b) (W / stepSize a b) :=
  h.cone (scale_positive ha hb) (scale_left ha hb) (Nat.min_le_right _ _)

def Limits (a b W : Nat) (P : Nat) (m : Int) :=
  m.natAbs ≤ driftCap (skip a b) (W / stepSize a b) ∧
  P ≤ m.natAbs * columnCap (skip a b) (W / stepSize a b)

theorem Tube.effective (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) :
    ∃ t P : Nat, ∃ m n : Int, 0 < P ∧ Opposite m n ∧ linear a b (m,n) = 0 ∧
      Limits a b W P m ∧ HighwayFrom s t P (m,n) ∧ readCycle s t P := by
  obtain ⟨t,P,m,n,hp,hs,hd,hc,hh,hr⟩ := effective_tail (h.normalized ha hb) hf
  exact ⟨t,P,m,n,hp,hs,h.tangent hh,⟨hd,hc⟩,hh,hr⟩

theorem Tube.period (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hh : HighwayFrom s t P (m,n)) (hm : m ≠ 0) :
    P ≤ m.natAbs * columnCap (skip a b) (W / stepSize a b) := by
  have hh' : HighwayFrom (run s T) t P (m,n) := by
    intro i hi
    simpa only [← run_add, Nat.add_assoc] using hh (T+i) (by omega)
  exact ((h.normalized ha hb).period hh' hm).2

end LangtonsAnt.Oblique
