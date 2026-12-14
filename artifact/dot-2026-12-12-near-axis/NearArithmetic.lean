import NearPeriod

/-!
# The strict-improvement region of the near-axis estimate
-/

namespace LangtonsAnt.NearAxis

/-- A normalized coefficient is a multiple of the parity gap.
This gives a sharp enough upper bound on the gcd without coprimality. -/
theorem gap_dvd (a b : Int) : gap a b ∣ 2*(a-3*b) := by
  rw [show 2*(a-3*b)=4*(2*a)-6*(a+b) by omega]
  exact Int.dvd_sub
    (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _))
    (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _))

theorem seven (a b : Int) (h : 3*(b.natAbs:Int)<a) : 7*a ≤ spread a b := by
  have hg := Int.le_of_dvd (show 0 < 2*(a-3*(b.natAbs:Int)) by omega)
    (gap_dvd a b.natAbs)
  have ha : (a.natAbs:Int)=a := by omega
  simp only [spread,bound,cost,ha]
  omega

/-- Strictly stronger than the 7a−gcd(a,b) estimate whenever 3|b|<a. -/
theorem improvement (a b : Int) (h : 3*(b.natAbs:Int)<a) :
    7*a-(Int.gcd a b:Int)<spread a b := by
  have := seven a b h
  have := Int.gcd_pos_of_ne_zero_left b (show a≠0 by omega)
  omega

/-- Combine the two bounds where the older one is available. -/
theorem combined_width {a b L U : Int} {P : Nat} {w : Nat → Bool}
    (ha : 0<a) (hb : 0≤b) (hle : b≤a)
    (hc : ConsistentWord P w) (hd : wordDrift P w=(b,-a))
    (hstrip : ∀ i, i<P → L≤a*(wordPos w i).1+b*(wordPos w i).2 ∧
      a*(wordPos w i).1+b*(wordPos w i).2≤U) :
    max (7*a-(Int.gcd a b:Int)) (spread a b) ≤ U-L := by
  have := FreshWedge.consistent_width ha hb hle hc hd hstrip
  have := consistent_width hc hd hstrip
  omega

end LangtonsAnt.NearAxis
