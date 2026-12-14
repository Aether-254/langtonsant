import PeakRow

/-!
# Sublinear occupation at every fixed depth below a ceiling

For n observations strictly below y+d, a site on row y occurs at
most M times where M^(2^d) ≤ (20*n)^(2^d−1). The board is arbitrary.
-/
namespace LangtonsAnt.Occupation
open DiagonalStrip

theorem hits_le (s : State) (x y : Int) (n : Nat) : hits s x y n ≤ n := by
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

private theorem maximizer (f : Int → Nat) (n : Nat) (h : ∀ z, f z ≤ n) :
    ∃ x, ∀ z, f z ≤ f x := by
  induction n with
  | zero => exact ⟨0,fun z => by have := h z;omega⟩
  | succ n ih =>
    by_cases hh : ∃ x, f x = n+1
    · obtain ⟨x,hx⟩ := hh
      exact ⟨x,fun z => by rw [hx];exact h z⟩
    · exact ih (fun z => by have := h z;have hn : f z ≠ n+1 := fun he => hh ⟨z,he⟩;omega)

private theorem descend {a b c d K : Nat} (h : a ^ 2 ≤ c*b) (w : b^d*c ≤ c^d*K) :
    a^(d*2)*c ≤ c^(d*2)*K := by
  rw [Nat.pow_mul',Nat.pow_mul,Nat.pow_two (c^d)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h d))
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_assoc (c^d) (c^d) K]
  exact Nat.mul_le_mul_left _ w

theorem scaled_line {s : State} {n K : Nat} (hn : 0 < n) (d : Nat) (y : Int)
    (hc : ∀ z, max 1 (hits s z (y+d) n) ≤ K) (x : Int) :
    (max 1 (hits s x y n))^(2^d) * (20*n) ≤ (20*n)^(2^d)*K := by
  induction d generalizing x y with
  | zero =>
    have ht := hc x
    rw [show y+((0 : Nat) : Int) = y by omega] at ht
    simp only [Nat.pow_zero,Nat.pow_one]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ht
  | succ d ih =>
    obtain ⟨u,hu⟩ := maximizer (fun z => hits s z (y+1) n) n
      (fun z => hits_le _ _ _ _)
    let A := hits s u (y+1) n
    have hx : hits s x y n ^ 2 ≤ 20*n * max 1 A := by
      rw [Nat.pow_two]
      apply Nat.le_trans (row_square (s := s) (y := y) (A := A) hu x)
      have hh : 8*A+12 ≤ 20*max 1 A := by omega
      have hw := Nat.mul_le_mul hh (eastMass_le s x y n)
      rwa [Nat.mul_right_comm] at hw
    have ht : (max 1 (hits s x y n))^2 ≤ 20*n * max 1 A := by
      by_cases hz : 1 ≤ hits s x y n
      · rw [show max 1 (hits s x y n) = hits s x y n by omega];exact hx
      · rw [show max 1 (hits s x y n) = 1 by omega,Nat.one_pow]
        exact Nat.mul_pos (by omega) (by omega)
    rw [Nat.pow_succ]
    apply descend ht
    exact ih (y+1) (by
      intro z
      rw [show y+1+d = y+((d+1 : Nat) : Int) by omega]
      exact hc z) u

theorem line_power {s : State} {n K : Nat} (d : Nat) (y : Int)
    (hc : ∀ z, max 1 (hits s z (y+d) n) ≤ K) (x : Int) :
    hits s x y n ^ (2^d) ≤ (20*n)^(2^d-1)*K := by
  have hd : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
  by_cases hn : 0 < n
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 20*n by omega)
    rw [Nat.mul_right_comm _ K (20*n),← Nat.pow_add_one, Nat.sub_add_cancel hd]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.le_max_right 1 _) _)) (scaled_line hn d y hc x)
  · rw [show hits s x y n = 0 by have := hits_le s x y n;omega, Nat.zero_pow hd]
    exact Nat.zero_le _

private theorem ceiling {s : State} {n d : Nat} {y : Int}
    (hc : ∀ t < n, (run s t).pos.2 < y+d) :
    ∀ z, max 1 (hits s z (y+d) n) ≤ 1 := by
  intro z
  have he : hits s z (y+d) n = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨ht,hp⟩ := mem_visitTimes.mp ht
    have := hc t ht
    rw [hp] at this
    simp at this
  simp [he]

theorem scaled {s : State} {n : Nat} (hn : 0 < n) (d : Nat) (y : Int)
    (hc : ∀ t < n, (run s t).pos.2 < y+d) (x : Int) :
    (max 1 (hits s x y n))^(2^d) * (20*n) ≤ (20*n)^(2^d) := by
  simpa only [Nat.mul_one] using scaled_line hn d y (ceiling hc) x

theorem depth_power {s : State} {n : Nat} (d : Nat) (y : Int)
    (hc : ∀ t < n, (run s t).pos.2 < y+d) (x : Int) :
    hits s x y n ^ (2^d) ≤ (20*n)^(2^d-1) := by
  simpa only [Nat.mul_one] using line_power d y (ceiling hc) x

theorem rate {s : State} {n : Nat} (d L : Nat) (y : Int)
    (hc : ∀ t < n, (run s t).pos.2 < y+d) (x : Int) (hn : (20*L)^(2^d) ≤ n) :
    L * hits s x y n ≤ n := by
  by_cases hz : 0 < n
  · apply Nat.le_of_not_gt
    intro h
    have hh : n ≤ L*max 1 (hits s x y n) :=
      Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
    have hx : n^(2^d)*(20*n) ≤ (20*L)^(2^d)*n^(2^d) := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh (2^d)))
      rw [Nat.mul_pow L,Nat.mul_assoc]
      have he := Nat.mul_le_mul_left (L^(2^d)) (scaled hz d y hc x)
      rw [← Nat.mul_pow (20*L) n,Nat.mul_assoc 20 L n,Nat.mul_left_comm 20 L,Nat.mul_pow L]
      exact he
    rw [Nat.mul_comm (n^(2^d))] at hx
    have := Nat.le_of_mul_le_mul_right hx (Nat.one_le_pow _ _ hz)
    omega
  · have := hits_le s x y n
    rw [show hits s x y n = 0 by omega,Nat.mul_zero]
    exact Nat.zero_le _

end LangtonsAnt.Occupation
