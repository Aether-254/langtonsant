import LanyardFee
import LanyardFind
import LanyardInterior

/-!
# Pay for each completed miss once

At the last settled boundary charge no terminal debt, one
short gap at most 18, or two pending gaps exactly 4. These
three allowances are alternatives, never added together.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

def allowance (i N : Nat) := if N=i then 0 else if N=i+1 then 18 else 4

def Last (τ : Nat → Nat) (N m : Nat) := cut τ m≤N ∧ N<cut τ (m+1)

theorem last (τ : Nat → Nat) (N : Nat) : ∃ m, Last τ N m := by
  obtain ⟨j,_,l,g⟩ := location (τ:=τ) (n:=0) (i:=N) (Nat.zero_le _)
  exact ⟨j,l,g⟩

theorem Block.billed (z : Block f r τ x N) (a : Prices f) (h : cut τ m≤N) :
    (τ 0:Int)+2*misses τ m≤pay τ (cut τ m) := by
  induction m with
  | zero => simp [cut,misses,pay]
  | succ m ih =>
    have y := cut_next τ m
    have l := ih (by omega)
    have w := z.fee (i:=cut τ m) a h
    rw [misses,cut]
    split
    next d => rw [←d.settled];omega
    next d => have g := w.resolve_left d;omega

theorem Block.bill (z : Block f r τ x N) (a : Prices f) (h : Last τ N m) :
    τ 0+28*N+2*misses τ m≤τ N+allowance (cut τ m) N := by
  have w := z.billed a h.1
  have d := z.end_debt a h.1 h.2
  unfold pay at w d
  unfold allowance
  split
  · omega
  split <;> omega

#print axioms last
#print axioms Block.billed
#print axioms Block.bill
end LangtonsAnt.Pigment.Lanyard
