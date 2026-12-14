import SiteClock

/-!
# Integer-line primitives

Signed finite sums from a fixed origin work for arbitrary functions:
no decay or finite-support condition. We also record propagation of
divisibility from the origin via neighboring sums.
-/
namespace LangtonsAnt.ReadClock

theorem carry {m a b : Int} (h : m ∣ a) (e : a = b) : m ∣ b := e ▸ h

private def upwards (f : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => upwards f k + f k

private def downwards (f : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => downwards f k + f (-(k+1 : Int))

def primitive (f : Int → Int) (z : Int) : Int :=
  upwards f z.toNat - downwards f (-z).toNat

theorem primitive_next (f : Int → Int) (z : Int) :
    primitive f (z+1) = primitive f z + f z := by
  unfold primitive
  by_cases hz : 0 ≤ z
  · rw [show (z+1).toNat = z.toNat+1 by omega,
      show (-(z+1)).toNat = (-z).toNat by omega,upwards,
      show (z.toNat:Int) = z by omega]
    omega
  · rw [show (-z).toNat = (-(z+1)).toNat+1 by omega,downwards,
      show -(((-(z+1)).toNat : Int)+1) = z by omega,
      show (z+1).toNat = z.toNat by omega]
    omega

theorem primitive_prev (f : Int → Int) (z : Int) :
    primitive f (z-1) + f (z-1) = primitive f z := by
  rw [← primitive_next,show z-1+1=z by omega]

theorem primitive_order {m : Int} (f : Int → Int) (h : ∀ z, m ∣ 4 * f z) (z : Int) :
    m ∣ 4 * primitive f z := by
  have hu : ∀ k, m ∣ 4 * upwards f k := by
    intro k
    induction k with
    | zero => simp [upwards]
    | succ k ih =>
      rw [upwards,Int.mul_add]
      exact Int.dvd_add ih (h _)
  have hd : ∀ k, m ∣ 4 * downwards f k := by
    intro k
    induction k with
    | zero => simp [downwards]
    | succ k ih =>
      rw [downwards,Int.mul_add]
      exact Int.dvd_add ih (h _)
  exact carry (Int.dvd_sub (hu z.toNat) (hd (-z).toNat)) (by unfold primitive;omega)

theorem along_line {m : Int} (f : Int → Int) (h : m ∣ f 0)
    (hs : ∀ i, m ∣ f i + f (i+1)) (z : Int) : m ∣ f z := by
  suffices ∀ k : Nat, ∀ t : Int, t.natAbs ≤ k → m ∣ f t from
    this z.natAbs z (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t ht
    rwa [show t=0 by omega]
  | succ k ih =>
    intro t ht
    by_cases hn : t < 0
    · exact carry (Int.dvd_sub (hs t) (ih (t+1) (by omega))) (by omega)
    by_cases he : t=0
    · rwa [he]
    have hh := hs (t-1)
    rw [show t-1+1=t by omega] at hh
    exact carry (Int.dvd_sub hh (ih (t-1) (by omega))) (by omega)

end LangtonsAnt.ReadClock
