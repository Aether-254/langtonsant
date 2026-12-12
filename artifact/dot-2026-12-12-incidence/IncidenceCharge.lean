import IncidenceRays

/-!
# Charging projected extrema through an arbitrary cut

An apex through L pays into the next valley in either time direction at
distance one or two. An isolated apex has exactly one such endpoint.
Each valley can take at most one payment per side. At depth L+2 it can
take only long payments, and cannot take them from *both* sides: this
would itself be an isolated extremum with two extremal endpoints.
-/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool} {t r : Bool} {L : Int}

def near (r t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) (i : Nat) :=
  bend w i && peaks t w L (ray r P i)
def far (r t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) (i : Nat) :=
  bend w i && !bend w (ray r P i) && peaks t w L (ray r P (ray r P i))

theorem near_spec (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    (hi : i < P) (ha : near r t P w L i = true) : dips t w (L+1) i = true := by
  obtain ⟨hb, hp⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨_, hs, hl⟩ := peak_slope (!r) hp
  rw [slope_ray r t h hi] at hs
  rw [level_ray r t h hv hi] at hl
  simp only [dips, through, valley, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hb, by rw [← slope_bend r t hb]; omega⟩, by omega⟩

theorem far_spec (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    (hi : i < P) (ha : far r t P w L i = true) : dips t w (L+2) i = true := by
  simp only [far, Bool.and_eq_true, Bool.not_eq_true'] at ha
  obtain ⟨_, hs, hl⟩ := peak_slope (!r) ha.2
  rw [slope_ray r t h (ray_lt r hi)] at hs
  have hc := slope_ray r t h hi
  rw [slope_straight r t ha.1.2] at hc
  rw [level_ray r t h hv (ray_lt r hi), level_ray r t h hv hi] at hl
  simp only [dips, through, valley, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ha.1.1, by rw [← slope_bend r t ha.1.1]; omega⟩, by omega⟩

theorem side_capacity (r t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) (i : Nat) :
    hit (near r t P w L i) + hit (far r t P w L i) ≤ 1 := by
  have aux : ∀ a b c d : Bool, c = true → b = true →
      hit (a && c) + hit (a && !b && d) ≤ 1 := by decide
  unfold near far
  by_cases ha : peaks t w L (ray r P i) = true
  · exact aux _ _ _ _ ha (peak_slope r ha).1
  · simp [ha, hit]; split <;> omega

theorem long_capacity (t : Bool) (L : Int) (h : ConsistentWord P w) (hi : i < P) :
    hit (far false t P w L i) + hit (far true t P w L i) ≤ 1 := by
  suffices ¬(far false t P w L i = true ∧ far true t P w L i = true) by
    have aux : ∀ a b : Bool, ¬(a = true ∧ b = true) → hit a + hit b ≤ 1 := by decide
    exact aux _ _ this
  rintro ⟨a, b⟩
  simp only [far, Bool.and_eq_true, Bool.not_eq_true'] at a b
  exact isolated h hi a.1.2 a.1.1 b.1.2 (((peak_slope false a.2).1).trans
    (peak_slope true b.2).1.symm)

theorem capacity (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) :
    hit (near false t P w L i) + hit (far false t P w L i) +
    (hit (near true t P w L i) + hit (far true t P w L i)) ≤
      2 * hit (dips t w (L+1) i) + hit (dip t w (L+2) i) := by
  by_cases hd : dips t w (L+1) i = true
  · rw [hd, show hit true = 1 from rfl]
    have a := side_capacity false t P w L i
    have b := side_capacity true t P w L i
    omega
  · have hn : ∀ r, near r t P w L i = false := by
      intro r
      exact Bool.eq_false_iff.mpr (fun he => hd (near_spec h hv hi he))
    rw [hn false, hn true, show hit false = 0 from rfl]
    have hlong := long_capacity t L h hi
    by_cases he : dip t w (L+2) i = true
    · rw [he, show hit true = 1 from rfl]
      omega
    · have hf : ∀ r, far r t P w L i = false := by
        intro r
        apply Bool.eq_false_iff.mpr
        intro hr
        have hu := far_spec h hv hi hr
        simp only [dip, here, dips, through, Bool.and_eq_true, decide_eq_true_eq] at hu hd he
        have lo : ¬level t w i ≤ L+1 := fun hL => hd ⟨hu.1, hL⟩
        have up := hu.2
        exact he ⟨hu.1, by omega⟩
      rw [hf false, hf true, show hit false = 0 from rfl]
      omega

theorem near_back (r t : Bool) (L : Int) (hi : i < P) :
    near (!r) t P w L (ray r P i) = (bend w (ray r P i) && peaks t w L i) := by
  rw [near, ray_back r hi]

theorem far_back (r t : Bool) (L : Int) (hi : i < P) :
    far (!r) t P w L (ray r P (ray r P i)) =
      (bend w (ray r P (ray r P i)) && !bend w (ray r P i) && peaks t w L i) := by
  rw [far, ray_back r (ray_lt r hi), ray_back r hi]

theorem coverage (t : Bool) (L : Int) (h : ConsistentWord P w) (hi : i < P) :
    hit (peaks t w L i) ≤
      hit (near (!true) t P w L (ray true P i)) +
      hit (far (!true) t P w L (ray true P (ray true P i))) +
      (hit (near (!false) t P w L (ray false P i)) +
      hit (far (!false) t P w L (ray false P (ray false P i)))) := by
  rw [near_back true t L hi, far_back true t L hi,
      near_back false t L hi, far_back false t L hi]
  have aux : ∀ p a b c d : Bool, (p = true → a = false → b = false → c ≠ d) →
      hit p ≤ hit (b && p) + hit (d && !b && p) +
        (hit (a && p) + hit (c && !a && p)) := by decide
  exact aux _ _ _ _ _ (fun hp ha hb => isolated h hi ha (peak_slope true hp).1 hb)

theorem incidence (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    counted P (peaks t w L) ≤
      2 * counted P (dips t w (L+1)) + counted P (dip t w (L+2)) := by
  let pay := fun r => counted P (near (!r) t P w L) + counted P (far (!r) t P w L)
  have eq (r : Bool) : pay r =
      counted P (fun i => near (!r) t P w L (ray r P i)) +
      counted P (fun i => far (!r) t P w L (ray r P (ray r P i))) := by
    rw [counted_ray r P (near (!r) t P w L),
        counted_ray r P (fun i => far (!r) t P w L (ray r P i)), counted_ray r P (far (!r) t P w L)]
  refine Nat.le_trans (m := pay true + pay false) ?_ ?_
  · rw [eq true, eq false]
    simp only [counted_tot, tot_add]
    exact tot_le (fun _ hi => coverage t L h hi)
  · dsimp only [pay]
    simp only [counted_tot, tot_mul, tot_add]
    exact tot_le (fun _ hi => capacity t L h hv hi)

end LangtonsAnt.S120.Incidence
