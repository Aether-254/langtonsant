import LanyardLedger

/-!
# A long settled price plateau in a finite window

L counts exact tiles, not individual gaps; each tile covers
one or two genuine consecutive spans. The terminal segment
ending at N is included in the elapsed time.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Last.unique (a : Last τ N i) (b : Last τ N j) : i=j := by
  have v : ¬i<j := fun l => Nat.not_le_of_gt a.2 (Nat.le_trans (cut_mono τ l) b.1)
  have w : ¬j<i := fun l => Nat.not_le_of_gt b.2 (Nat.le_trans (cut_mono τ l) a.1)
  omega

theorem Last.size (h : Last τ N m) : N≤2*m+misses τ m+2 := by
  have y := cut_budget τ m
  have d := cut_next τ m
  have l := h.2
  omega

theorem Block.stretch (z : Block f r τ x N) (a : Prices f) {Q L : Nat}
    (e : τ N+18≤τ 0+28*N+2*Q)
    (g : 2*((Q+1)*L)+Q+1≤N) :
    ∃ j, cut τ (j+L)≤N ∧ Stretch τ j L := by
  obtain ⟨m,h⟩ := last τ N
  have b := z.bill a h
  have v : allowance (cut τ m) N≤18 := by
    unfold allowance;split
    · omega
    split <;> omega
  have w := h.size
  obtain ⟨j,l,y⟩ := find (τ:=τ) (m:=m) (Q:=Q) (L:=L) (by omega) (by omega)
  exact ⟨j,Nat.le_trans (cut_mono τ l) h.1,y⟩

#print axioms Last.unique
#print axioms Last.size
#print axioms Block.stretch
end LangtonsAnt.Pigment.Lanyard
