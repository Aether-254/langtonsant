import LanyardFinite
import MastWindow

/-!
# Late windows without two-mark completion

K excludes the two exceptional tile leaders strictly above it.
One such threshold works in every chart and every finite block.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

def Clear (τ : Nat → Nat) (N : Nat) :=
  ∀ i<N, τ (i+1)=τ i+20 ∨ τ i+24≤τ (i+1)

theorem late (h : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ {r τ x N}, Block f r τ x N → (K:Int)<Bight.level r (x 0) → Clear τ N := by
  obtain ⟨K,b⟩ := Mast.obstruction h
  refine ⟨K,?_⟩
  intro r τ x N z g i l
  have y := b r (τ i) (τ (i+1)) (x i) (x (i+1))
    (by rw [z.level (Nat.le_of_lt l)];omega) (z i l)
  by_cases e : τ (i+1)<τ i+24
  · exact .inl (y e)
  exact .inr (by omega)

theorem Clear.exact (c : Clear τ N) (h : i<N) (g : Tile τ i) : τ (i+1)=τ i+28 := by
  have w := c i h
  rcases g with e|⟨e,_⟩|⟨e,_⟩ <;> omega

theorem Block.width (z : Block f r τ x N) (a : Prices f) (c : Clear τ N)
    (l : i+2≤N) : advance τ i≤i+2 := by
  unfold advance
  split
  · omega
  rcases a.cover (z i (by omega)) (by omega) (z.second l) with b|⟨b,_⟩
  · rw [ite_eq_left b];omega
  have w := c i (by omega)
  omega

#print axioms late
#print axioms Clear.exact
#print axioms Block.width
end LangtonsAnt.Pigment.Lanyard
