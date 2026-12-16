import QuietSkewBound

/-!
# Optimal startup credit and all-start denominators under skew

The numerator is (n+c)−h, saturating at zero *after* adding c.
All optimality claims use positive denominators. The finite
version needs at most a black sites, covered during the first
a reads, also when a is less than the effective width.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Skew
open Pigment.Ledger (Covered)
open Start (peak credit)
open Exact (Q price)

def Quote (W a p h d c : Nat) :=
  ∀ s : State, ∀ n, (((n+c-h)/d : Nat) : Int) ≤ bill s W a n p

def FiniteQuote (W a p h d c : Nat) :=
  ∀ f : FiniteState, f.black.Nodup → f.black.length≤a → Covered f a →
    ∀ n, (((n+c-h)/d : Nat) : Int) ≤ bill f.toState W a n p

def fare (W p h : Nat) := price W-(p+h)

variable {W a n p h c d : Nat}

theorem positive (hh : p+h≤W%4) : 0<fare W p h := by
  have hm := Width.linear W
  unfold fare price
  omega

theorem finite (hu : Quote W a p h d c) : FiniteQuote W a p h d c :=
  fun f _ _ _ => hu f.toState

theorem necessary (hW : 0<W) (hp : p≤W%4) (hd : 0<d)
    (hf : FiniteQuote W a p h d c) : c+peak W a<d+p+h := by
  have ht := paid hp a
  obtain ⟨f,h₀,h₁,h₂,hz⟩ := witness hW hp (by omega : peak W a-p+p≤peak W a)
  have hu := hf f h₀ h₁ h₂ (peak W a-p)
  rw [hz] at hu
  have hi := (Nat.div_lt_iff_lt_mul hd).mp (by omega : (peak W a-p+c-h)/d<1)
  rw [Nat.one_mul] at hi
  omega

theorem finite_optimal (hW : 0<W) (hh : p+h≤W%4) (hd : fare W p h≤d) :
    FiniteQuote W a p h d c ↔ c+peak W a<d+p+h := by
  have hp := positive hh
  constructor
  · exact necessary hW (by omega) (by omega)
  · intro hc
    exact finite (sufficient hW hh (by unfold fare at hd;omega) hc)

theorem optimal (hW : 0<W) (hh : p+h≤W%4) (hd : fare W p h≤d) :
    Quote W a p h d c ↔ c+peak W a<d+p+h := by
  constructor
  · exact fun h => (finite_optimal hW hh hd).mp (finite h)
  · exact sufficient hW hh (by unfold fare at hd;omega)

theorem exact_credit (hW : 0<W) (hh : p+h≤W%4) :
    Quote W a p h (fare W p h) c ↔ c≤credit W a := by
  rw [optimal hW hh (Nat.le_refl _)]
  have hm := Width.linear W
  have hu := Start.uniform hW a
  unfold fare credit price
  omega

theorem credited (hW : 0<W) (hh : p+h≤W%4) (s : State) (a n : Nat) :
    (((n+credit W a-h)/fare W p h : Nat) : Int) ≤ bill s W a n p :=
  (exact_credit hW hh).mpr (Nat.le_refl _) s n

theorem all_finite (hW : 0<W) (hh : p+h≤W%4) (hd : 0<d) :
    (∀ a, FiniteQuote W a p h d c) ↔ fare W p h+c ≤ d := by
  have hm := Width.linear W
  constructor
  · intro hu
    have ht := necessary hW (by omega : p≤W%4) hd (hu W)
    rw [Start.filled (Nat.le_refl W)] at ht
    unfold fare price
    omega
  · intro hl a
    apply (finite_optimal hW hh (by omega : fare W p h≤d)).mpr
    have hu := Start.uniform hW a
    unfold fare price at hl
    omega

theorem all_optimal (hW : 0<W) (hh : p+h≤W%4) (hd : 0<d) :
    (∀ a, Quote W a p h d c) ↔ fare W p h+c ≤ d := by
  constructor
  · exact fun hu => (all_finite hW hh hd).mp (fun a => finite (hu a))
  · intro hl a
    have he : fare W p h≤d := by omega
    rw [optimal hW hh he,←finite_optimal hW hh he]
    exact (all_finite hW hh hd).mpr hl a

end LangtonsAnt.BlackCountBound.Sluice.Skew
