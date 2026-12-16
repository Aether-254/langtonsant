import SnowTwinPeak

/-!
# All maximizers of the two-arm family

The arithmetic support line may have an extra integral midpoint.
That point must have even 2B = k². The parity check is part of
the exact family classification below.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff

variable {B D k x d : Nat}

theorem square_even (h : 2*B=k*k) : k%2=0 := by
  have he : k*k%2=0 := by omega
  rw [Nat.mul_mod] at he
  have hu : k%2=0 ∨ k%2=1 := by omega
  rcases hu with ha|ha
  · exact ha
  rw [ha] at he
  contradiction

theorem midway (hd : 0<d) :
    Peak (d*k) d B (2*k+1) ↔ 2*B=k*k ∧ k%2=0 := by
  have hg := cusp (k:=k) (d:=d) (Nat.le_refl _) (Nat.mul_le_mul_left d (Nat.le_succ k))
  rw [copeak hg,feasible,double_sq,twice]
  rw [show 2*k+2=2*k+1+1 by omega,Nat.mul_succ (d*k) (2*k+1),
    Nat.mul_succ k k,Nat.mul_add d (k*k) k]
  constructor
  · rintro ⟨_,h⟩
    have he : d*(2*B)=d*(k*k) := by omega
    have hh := Nat.eq_of_mul_eq_mul_left hd he
    exact ⟨hh,square_even hh⟩
  · rintro ⟨he,_⟩
    rw [he]
    omega

def Roster (x d k B D : Nat) : Prop :=
  (B=tri k ∧ D=2*k+2) ∨
  (x=d*k ∧ ((B=tri (k-1) ∧ D=2*k) ∨ (2*B=k*k ∧ k%2=0 ∧ D=2*k+1)))

theorem roster (hx : 0<x) (hd : 0<d) (hl : d*k≤x) (hu : x<d*(k+1)) :
    Peak x d B D ↔ Roster x d k B D := by
  have hc := cusp hl (Nat.le_of_lt hu)
  have left : Peak (d*k) d (tri k) (2*k+2) :=
    cusp (Nat.le_refl _) (Nat.mul_le_mul_left d (Nat.le_succ k))
  have right : Peak (d*(k+1)) d (tri k) (2*k+2) :=
    cusp (Nat.mul_le_mul_left d (Nat.le_succ k)) (Nat.le_refl _)
  have previous (he : x=d*k) :
      0<k ∧ d*(k-1)<x ∧ Peak x d (tri (k-1)) (2*k) := by
    have hk : 0<k := by
      by_cases h : k=0
      · rw [h,Nat.mul_zero] at he;omega
      omega
    have ht : d*(k-1)<x := by
      rw [he]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hd
    refine ⟨hk,ht,?_⟩
    have ha : x≤d*(k-1+1) := by rw [Nat.sub_add_cancel hk,←he];exact Nat.le_refl _
    have hh := cusp (Nat.le_of_lt ht) ha
    rwa [show 2*(k-1)+2=2*k by omega] at hh
  constructor
  · intro h
    have hu' := ordered hu h right
    by_cases hp : D=2*k+2
    · subst D
      exact .inl ⟨same hd h hc,rfl⟩
    have he : x=d*k := by
      by_cases hg : d*k<x
      · have := ordered hg left h
        omega
      omega
    obtain ⟨hk,ht,ha⟩ := previous he
    have hp' : Peak (d*(k-1)) d (tri (k-1)) (2*k) := by
      have hh := cusp (k:=k-1) (d:=d) (Nat.le_refl _)
        (Nat.mul_le_mul_left d (Nat.le_succ _))
      rwa [show 2*(k-1)+2=2*k by omega] at hh
    have hl' := ordered ht hp' h
    refine .inr ⟨he,?_⟩
    have hh : D=2*k ∨ D=2*k+1 := by omega
    rcases hh with hj|hj
    · subst D
      exact .inl ⟨same hd h ha,rfl⟩
    · rw [he,hj] at h
      obtain ⟨he,hk⟩ := (midway hd).mp h
      exact .inr ⟨he,hk,hj⟩
  · rintro (⟨rfl,rfl⟩|⟨he,⟨rfl,rfl⟩|⟨hh,hk,rfl⟩⟩)
    · exact hc
    · exact (previous he).2.2
    · rw [he]
      exact (midway hd).mpr ⟨hh,hk⟩

theorem all_peaks (hx : 0<x) (hd : 0<d) :
    Peak x d B D ↔ Roster x d (x/d) B D := by
  have := Nat.div_add_mod x d
  have := Nat.mod_lt x hd
  exact roster hx hd (by omega) (by rw [Nat.mul_succ];omega)

#print axioms midway
#print axioms roster
#print axioms all_peaks
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff
