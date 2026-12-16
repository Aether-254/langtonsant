import QuietPairRoster

/-!
# The synchronized two-endpoint weight

Square the mask count to keep everything integral. A tilt of 7
balances two odd-visit sites with one even-visit site; either
choice consumes at least two transitions.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment.Gloss (volume)
open Pigment.Prism (span tree)
open HueMarks (Word)

theorem odd_factor (r e v : Nat) :
    7^(r+2*e)*(2^(r+e)*(2^r*v))^2=16^r*4^e*7^r*(7^e*v)^2 := by
  rw [show (16:Nat)=2*2*2*2 by decide,show (4:Nat)=2*2 by decide,Nat.two_mul]
  simp only [Nat.pow_two,Nat.pow_add,Nat.mul_pow]
  ac_rfl

theorem even_factor (r e f : Nat) :
    16^r*4^e*7^r*(8^e*7^f)^2=16^(r+2*e)*7^(r+2*f) := by
  have hh : 4^e*(8^e*8^e)=16^e*16^e := by
    rw [←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow]
  rw [Nat.two_mul,Nat.two_mul]
  simp only [Nat.pow_two,Nat.pow_add]
  rw [←hh]
  ac_rfl

theorem square_price (r e k : Nat) :
    7^(r+2*e)*(2^(r+e)*toll r e k)^2≤16^(r+2*e)*7^k := by
  rw [toll]
  split
  · rename_i hk
    rw [odd_factor]
    have h := HueMirror.volume_tilt (t:=7) (by decide) e ((k-r)/2)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    rw [even_factor]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  simp

theorem pad {q n L k : Nat} (hq : q≤n) (h : 7^q*L^2≤16^q*7^k) :
    7^n*L^2≤16^n*7^k := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+q := ⟨n-q,by omega⟩
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) h

theorem local_price {w : Word} {n : Nat} (h : w∈tree n) (k : Nat) :
    7^n*(2^span w*charge k w)^2≤16^n*7^k := by
  have ht := parts (parity w)
  rw [width] at ht
  rw [←ht,charge]
  exact pad (used h) (square_price _ _ _)

end LangtonsAnt.BlackCountBound.Sluice.HuePair
