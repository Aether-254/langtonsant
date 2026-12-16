import StrideDecision

/-!
# The heavier parity minimizes the bound; strict improvement on the unweighted count
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

variable {p a b q : Nat}

theorem gaps_mono (ha : 0<a) (h : a≤b) : gaps p b≤gaps p a := by
  have h₁ := (gaps_iff (p:=p) ha).mp (Nat.le_refl _)
  have h₂ := Nat.mul_le_mul_left (gaps p a) h
  apply (gaps_iff (by omega : 0<b)).mpr
  unfold retreat at *
  omega

theorem window_mono (ha : 0<a) (h : a≤b) : window p b≤window p a := by
  rw [window_eq,window_eq]
  exact Nat.mul_le_mul (by omega) (gaps_mono ha h)

theorem denser (l : List Bool) (d : Nat) (h : 0<speed l d) :
    window (half l.length) (fee l)≤window (half l.length) (speed l d) := by
  apply window_mono h
  rw [fee_max,speed]
  have hd : d%2=0 ∨ d%2=1 := by omega
  rcases hd with hd|hd <;> rw [hd] <;> omega

theorem window_one (ha : 0<a) :
    window p a≤2*(p-1)*((p-1)/2) := by
  have he : gaps p 1=(p-1)/2 := by unfold gaps retreat;omega
  have h := window_mono (p:=p) (Nat.zero_lt_succ 0) ha
  rwa [window_eq p 1,he] at h

theorem even_bound (ha : 0<a) (hq : q%2=0) :
    window (half q) a≤(q-2)*((q-2)/4) := by
  have h := window_one (p:=half q) ha
  rwa [show 2*(half q-1)=q-2 by rw [half,ite_eq_left hq];omega,
    show (half q-1)/2=(q-2)/4 by rw [half,ite_eq_left hq];omega] at h

theorem smaller (hq : 3≤q) (ha : 0<a) :
    window (half q) a<memory q ∧ limit (half q) a<budget q ∧
    tick (half q) (limit (half q) a)<tick q (budget q) := by
  have hp : half q≤q := by unfold half;split <;> omega
  have hd : 0<depth q := by unfold depth;omega
  have hw : window (half q) a<memory q := by
    apply Nat.lt_of_le_of_lt (window_one ha)
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (half q-1)/2≤depth q by unfold depth;omega))
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hl : limit (half q) a<budget q := Nat.pow_lt_pow_right (by omega) hw
  exact ⟨hw,hl,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2*half q≤2*q by omega))
    (Nat.mul_lt_mul_of_pos_left hl (by omega))⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.gaps_mono
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.window_mono
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.denser
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.window_one
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.even_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.smaller
