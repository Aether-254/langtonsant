import CrownIsolation

/-!
The two views of the short ramp have identical arithmetic. Write
e = min a b, c = max a b - e, and g = gcd (2*e) c. Width is the
difference of the strip endpoints; the coefficients need not be primitive.
-/
namespace LangtonsAnt.Oblique.Ridge
open CrownIsolation

variable {e c W : Nat}

structure Costs (e c W : Nat) : Prop where
  inward : 16*e ≤ W+c+Nat.gcd (2*e) c
  outward : 14*e+8*c ≤ W+Nat.gcd (2*e) c ∨ 16*e+3*c ≤ W+Nat.gcd (2*e) c

theorem Costs.near (h : Costs e c W) (hc : 0 < c) (hw : W ≤ 16*e) :
    14*e+8*c ≤ W+Nat.gcd (2*e) c := by
  have := Nat.gcd_le_right (2*e) hc
  have := h.outward
  omega

/-- Uniform in the scale; the gcd correction can be much smaller than c. -/
theorem Costs.aligned (h : Costs e c W) : 142*e ≤ 9*(W+Nat.gcd (2*e) c) := by
  have := h.inward
  have := h.outward
  omega

theorem Costs.gap (h : Costs e c W) (hc : 0 < c) :
    140*e ≤ 9*W ∧ (9*W ≤ 140*e → ∃ m, 0 < m ∧ e=9*m ∧ c=2*m ∧ W=140*m) := by
  have := Nat.gcd_le_right (2*e) hc
  have := h.inward
  have := h.outward
  refine ⟨by omega,fun _ => ⟨e-4*c,by omega,by omega,by omega,by omega⟩⟩

/-- The least permitted widths on the four rays below or at 47/3.
These are necessary arithmetic conditions, not existence assertions. -/
def Spectrum (e c W : Nat) : Prop :=
  (∃ m, e=9*m ∧ c=2*m ∧ 140*m ≤ W) ∨
  (e=5*c ∧ 78*c ≤ W) ∨
  (∃ m, e=11*m ∧ c=2*m ∧ 172*m ≤ W) ∨
  (e=6*c ∧ W=94*c)

theorem Costs.phase (h : Costs e c W) (hc : 0 < c) (hw : 3*W ≤ 47*e) :
    Nat.gcd (2*e) c = c := by
  have := h.inward
  have := h.near hc (by omega)
  rcases splitDivisor hc (Nat.gcd_dvd_right (2*e) c) with he|he|he
  · exact he.symm
  · have hv : 2*e=9*c := by omega
    have hdiv : c ∣ Nat.gcd (2*e) c := Nat.dvd_gcd ⟨9,by omega⟩ (Nat.dvd_refl c)
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  · omega

theorem Costs.spectrum (h : Costs e c W) (hc : 0 < c) (hw : 3*W ≤ 47*e) :
    Spectrum e c W := by
  have hd := Nat.gcd_dvd_left (2*e) c
  have h₁ := h.inward
  have h₂ := h.near hc (by omega)
  rw [h.phase hc hw] at hd h₁ h₂
  have h9 := multiple_gap hd (k:=8) (by omega)
  by_cases h9' : 9*c < 2*e
  · have h10 := multiple_gap hd h9'
    by_cases h10' : 10*c < 2*e
    · have h11 := multiple_gap hd h10'
      by_cases h11' : 11*c < 2*e
      · have h12 := multiple_gap hd h11'
        exact .inr (.inr (.inr (by omega)))
      · exact .inr (.inr (.inl ⟨e-5*c,by omega,by omega,by omega⟩))
    · exact .inr (.inl (by omega))
  · exact .inl ⟨e-4*c,by omega,by omega,by omega⟩

theorem Costs.next (h : Costs e c W) (hc : 0 < c) (h9 : 2*e ≠ 9*c) :
    78*e ≤ 5*W ∧ (5*W ≤ 78*e → e=5*c ∧ W=78*c) := by
  by_cases hw : 3*W ≤ 47*e
  · rcases h.spectrum hc hw with ⟨m,hm⟩ | he | ⟨m,hm⟩ | he <;> omega
  · omega

theorem Costs.two (h : Costs e c W) (hc : 0 < c) (hw : 11*W < 172*e) :
    (∃ m, e=9*m ∧ c=2*m ∧ 140*m ≤ W) ∨ (e=5*c ∧ 78*c ≤ W) := by
  rcases h.spectrum hc (by omega) with he | he | ⟨m,hm⟩ | he
  · exact .inl he
  · exact .inr he
  all_goals omega

-- Sharpness of the arithmetic, without any trajectory hypothesis.
example : Costs 9 2 140 ∧ Costs 5 1 78 ∧ Costs 11 2 172 ∧ Costs 6 1 94 := by
  repeat' first | apply And.intro | apply Costs.mk
  all_goals decide +kernel

#print axioms Costs.aligned
#print axioms Costs.gap
#print axioms Costs.next
#print axioms Costs.spectrum
end LangtonsAnt.Oblique.Ridge
