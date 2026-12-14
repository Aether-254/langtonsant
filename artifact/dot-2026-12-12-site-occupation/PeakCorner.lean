import PeakDepth

/-!
# Local occupation under an L-shaped boundary condition

Only observations on a finite row segment and on the segment immediately
above it enter the estimate. The right endpoint is a boundary site. There
is no assumption on either of the other two sides, or outside the box.
-/
namespace LangtonsAnt.Occupation

/-- Count on the half-open segment [x,x+w) of row y. -/
def segment (s : State) (x y : Int) (n : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => hits s x y n + segment s (x+1) y n w

theorem segment_decomp (s : State) (x y : Int) (n w : Nat) :
    segment s x y n w + eastMass s (x+w) y n = eastMass s x y n := by
  induction w generalizing x with
  | zero => simp [segment]
  | succ w ih =>
    rw [segment, show x+((w+1 : Nat) : Int) = x+1+w by omega,
      Nat.add_assoc,ih,mass_step]

theorem segment_le (s : State) (x y : Int) (n w : Nat) : segment s x y n w ≤ n := by
  have := segment_decomp s x y n w
  have := eastMass_le s x y n
  omega

private theorem jump {a b A : Nat} (hs : a ≤ b+4*A+6) :
    a^2 ≤ b^2 + (8*A+12)*a := by
  rw [Nat.pow_two,Nat.pow_two]
  by_cases he : b ≤ a
  · have hx := Nat.mul_le_mul_right a hs
    have hy := Nat.mul_le_mul_left b hs
    have hz := Nat.mul_le_mul_left A he
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm b 6,
      Nat.mul_assoc,Nat.mul_left_comm b 4,Nat.mul_comm b A] at hx hy ⊢
    omega
  · exact Nat.le_trans (Nat.mul_le_mul (by omega : a ≤ b) (by omega : a ≤ b))
      (Nat.le_add_right _ _)

theorem segment_square {s : State} {n A : Nat} (x y : Int) (w : Nat)
    (h : ∀ z, x ≤ z → z ≤ x+w → hits s z (y+1) n ≤ A) :
    ∀ z, x ≤ z → z ≤ x+w →
      hits s z y n ^ 2 ≤ hits s (x+w) y n ^ 2 + (8*A+12) * segment s x y n w := by
  induction w generalizing x with
  | zero =>
    intro z hl hr
    rw [show z=x by omega]
    simp [segment]
  | succ w ih =>
    have hx : x+((w+1 : Nat) : Int) = x+1+w := by omega
    have hb := ih (x+1) (fun z hl hr => h z (by omega) (by omega))
    intro z hl hr
    rw [segment,Nat.mul_add,hx]
    by_cases hz : z=x
    · subst z
      have hh := jump (a := hits s x y n) (b := hits s (x+1) y n) (A := A) (by
        have := slope s x y n
        have := h x (by omega) (by omega)
        have := h (x+1) (by omega) (by omega)
        omega)
      have := hb (x+1) (by omega) (by omega)
      omega
    · have := hb z (by omega) (by omega)
      omega

theorem segment_peak (s : State) (x y : Int) (n w : Nat) :
    ∃ u, x ≤ u ∧ u ≤ x+w ∧ ∀ z, x ≤ z → z ≤ x+w → hits s z y n ≤ hits s u y n := by
  induction w generalizing x with
  | zero =>
    refine ⟨x, by omega, by omega, ?_⟩
    intro z hl hr
    rw [show z=x by omega]
    exact Nat.le_refl _
  | succ w ih =>
    obtain ⟨u,hl,hr,hu⟩ := ih (x+1)
    by_cases hh : hits s x y n ≤ hits s u y n
    · refine ⟨u,by omega,by omega,?_⟩
      intro z ha hb
      by_cases he : z=x
      · rwa [he]
      · exact hu z (by omega) (by omega)
    · refine ⟨x,by omega,by omega,?_⟩
      intro z ha hb
      by_cases he : z=x
      · rw [he];exact Nat.le_refl _
      · exact Nat.le_trans (hu z (by omega) (by omega)) (by omega)

theorem corner_square {s : State} {n w K A : Nat} {x y : Int}
    (hk : 1 ≤ K) (hA : K ≤ A) (he : hits s (x+w) y n ≤ K)
    (hn : ∀ z, x ≤ z → z ≤ x+w → hits s z (y+1) n ≤ A)
    (z : Int) (hl : x ≤ z) (hr : z ≤ x+w) :
    max K (hits s z y n) ^ 2 ≤ (K+20*segment s x y n w) * A := by
  have hu : hits s (x+w) y n ^ 2 ≤ K*A := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul he (by omega)
  have hv := Nat.mul_le_mul_right (segment s x y n w) (show 8*A+12 ≤ 20*A by omega)
  rw [Nat.add_mul,Nat.mul_right_comm 20 _ A]
  by_cases hh : K ≤ hits s z y n
  · have := segment_square x y w hn z hl hr
    rw [show max K (hits s z y n) = hits s z y n by omega]
    omega
  · rw [show max K (hits s z y n) = K by omega,Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hA) (Nat.le_add_right _ _)

end LangtonsAnt.Occupation
