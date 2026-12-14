import ClockSplit
import ClockTorsion

/-!
# An exact local test for additive endpoint decoders

A cost C charged at each observation has a linear flip-weight
plus pose decoder modulo m iff every unit square has total cost D
with m dividing 4D. The statement is uniform in the conserved axis
class. A successful test gives explicit coefficients and potential.
-/
namespace LangtonsAnt.ReadClock

private theorem reverse_square {m a : Int} {C W : Point → Int}
    {P : Point → Direction → Int} (h : Additive m a C W P) (p : Point)
    (hp : (weight p + 0) % 2 = a % 2) :
    m ∣ 4 * (C p + C (move p .south) + C (move (move p .south) .west) +
      C (move p .west)) := by
  let q := move p .south
  let r := move q .west
  let z := move p .west
  have hq : (weight q + if Direction.east.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [q,move,weight,Direction.horizontal] at hp ⊢
    omega
  have hr : (weight r + if Direction.south.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [r,q,move,weight,Direction.horizontal] at hp ⊢
    omega
  have hz : (weight z + if Direction.west.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [z,move,weight,Direction.horizontal] at hp ⊢
    omega
  have ha := Int.dvd_add
    (Int.dvd_add (coefficient_order h p .north hp) (coefficient_order h q .east hq))
    (Int.dvd_add (coefficient_order h r .south hr) (coefficient_order h z .west hz))
  have hb := Int.dvd_add
    (Int.dvd_add (Int.dvd_of_emod_eq_zero (h p .north hp true))
      (Int.dvd_of_emod_eq_zero (h q .east hq true)))
    (Int.dvd_add (Int.dvd_of_emod_eq_zero (h r .south hr true))
      (Int.dvd_of_emod_eq_zero (h z .west hz true)))
  have hc : m ∣ C p+C q+C r+C z + W p + W q + W r + W z := by
    apply carry hb
    change (C p + -P z .west - -P p .north - (-1)*W p +
      (C q + -P (move q .north) .north - -P q .east - (-1)*W q) +
      (C r + -P (move r .east) .east - -P r .south - (-1)*W r +
        (C z + -P (move z .south) .south - -P z .west - (-1)*W z))) = _
    rw [show move q .north = p by simp [q,move],
      show move r .east = q by simp [r,move],show move z .south = r by rfl]
    omega
  have hd := Int.dvd_add hc hc
  change m ∣ 4 * (C p+C q+C r+C z)
  exact carry (Int.dvd_sub (Int.dvd_add hd hd) ha) (by omega)

theorem necessary {m a : Int} {C W : Point → Int} {P : Point → Direction → Int}
    (h : Additive m a C W P) : SquareRule m C := by
  intro x y
  let p : Point := (x+1,y+1)
  have hs : m ∣ 4 * (C p + C (move p .south) + C (move (move p .south) .west) +
      C (move p .west)) := by
    by_cases hp : (weight p + 1) % 2 = a%2
    · exact square_order h p hp
    · exact reverse_square h p (by omega)
  apply carry hs
  simp [p,move]
  omega

def weights (a : Int) (C : Point → Int) : Point → Int := payment a (rest C)

def potential (C : Point → Int) (q : Point) (d : Direction) : Int :=
  flow (rest C) q d + adjust C q d

theorem sufficient {m : Int} {C : Point → Int} (a : Int) (h : SquareRule m C) :
    Additive m a C (weights a C) (potential C) := by
  intro q d hd b
  have ht := torsion_clock a (rest_order h) q d hd b
  have ha := adjust_step C q d b
  apply Int.emod_eq_zero_of_dvd
  apply carry (Int.dvd_of_emod_eq_zero ht)
  unfold potential weights
  rw [show rest C q = C q - stripeX C q - stripeY C q by rfl]
  omega

theorem classification (m a : Int) (C : Point → Int) :
    (∃ W P, Additive m a C W P) ↔ SquareRule m C := by
  constructor
  · rintro ⟨W,P,h⟩
    exact necessary h
  · intro h
    exact ⟨_,_,sufficient a h⟩

end LangtonsAnt.ReadClock
