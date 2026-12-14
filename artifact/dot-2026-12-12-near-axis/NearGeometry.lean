import Init.Data.Int.Gcd

/-!
# A parity-sensitive slab bound for an oblique integer strip

Coordinates are (x,y) and the relevant motion is southward. Reverse
only the transverse coordinate when the signed slope requires it.
No reflection symmetry of ant motion is assumed.
-/

namespace LangtonsAnt.NearAxis

def gap (a b : Int) : Int := Int.gcd (2*a) (a+b)

def cost (a b H D : Int) : Int := (H+1)*a - (D-1)*b - gap a b

def bound (a b : Int) : Int :=
  let k : Int := b.natAbs
  max (cost a k 10 20) (max (cost a k 9 11) (cost a k 8 7))

def across (rev : Bool) (x : Int) := if rev then -x else x

def origin (rev : Bool) (u H : Int) := if rev then -u-H else u+1

def residual (rev : Bool) (H p : Int) := if rev then p-1 else p-H

theorem aperture {rev : Bool} {x u H : Int}
    (hl : u<across rev x) (hu : across rev x≤u+H) :
    origin rev u H ≤ x ∧ x < origin rev u H + H := by
  cases rev <;> simp [across,origin] at hl hu ⊢ <;> omega

theorem alignment {rev : Bool} {u Y H p : Int} (hp : 0≤p ∧ p<2)
    (ha : (u+Y)%2=residual rev H p%2) :
    (-Y+origin rev u H+H+1)%2=p := by
  cases rev <;> simp [origin,residual] at ha ⊢ <;> omega

theorem shift_level (a b p Z Y : Int) :
    a*(p+2*(Z-1)+Y)+b*Y = a*p + ((2*a)*(Z-1)+(a+b)*Y) := by
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm a 2,Int.mul_assoc 2 a,Int.add_mul]
  omega

theorem slab_geometry {a b H D L U u Y x y : Int} {rev : Bool}
    (ha : 0<a) (hb : 0≤b)
    (hnear : L-gap a b ≤ a*u+b*Y) (hprev : a*u+b*Y<L)
    (hnarrow : U-L<cost a b H D)
    (hl : L≤a*across rev x + b*y) (hu : a*across rev x + b*y≤U)
    (ht : y≤Y) (hd : Y-D<y) :
    origin rev u H≤x ∧ x<origin rev u H+H := by
  apply aperture
  · apply Int.lt_of_not_ge
    intro hx
    have := Int.mul_le_mul_of_nonneg_left hx (by omega : 0≤a)
    have := Int.mul_le_mul_of_nonneg_left ht hb
    omega
  · apply Int.le_of_not_gt
    intro hx
    have hx' := Int.mul_le_mul_of_nonneg_left
      (show u+(H+1)≤across rev x by omega) (by omega : 0≤a)
    have hy' := Int.mul_le_mul_of_nonneg_left (show Y-(D-1)≤y by omega) hb
    rw [Int.mul_add,Int.mul_comm a (H+1)] at hx'
    rw [Int.mul_sub,Int.mul_comm b (D-1)] at hy'
    unfold cost at hnarrow
    omega

end LangtonsAnt.NearAxis
