import PassageThreshold

/-!
# Closed-form depth without a two-level offset

Write L = floor(log₂ floor(log₂ N)), J = floor(log₂(floor(log₂ L)+3)).
The power threshold fits already at k=L−J, rather than L−J−2.
-/
namespace LangtonsAnt.FinitePassage

def treeDepth (N : Nat) : Nat :=
  N.log2.log2-(N.log2.log2.log2+3).log2

private theorem tree_base {k L : Nat} (hp : 0<k) (hk : k≤L) :
    8*k+2 ≤ 2^(2^((L.log2+3).log2+1)) := by
  have hh : L<2^(L.log2+1) := (Nat.log2_lt (show L≠0 by omega)).mp (by omega)
  have hj : L.log2+3 < 2^((L.log2+3).log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<2)
    (show L.log2+1+3≤2^((L.log2+3).log2+1) by omega))
  rw [Nat.pow_add 2 _ 3]
  omega

theorem tree_fits {N : Nat} (hp : 0<treeDepth N) :
    depthThreshold (treeDepth N) ≤ N := by
  let L := N.log2.log2
  let J := (L.log2+3).log2
  let k := treeDepth N
  have he : k=L-J := rfl
  have hk : 0<k := hp
  have hn : N≠0 := by
    have : 0<L := by omega
    intro hz;unfold L at this;rw [hz,Nat.log2_zero,Nat.log2_zero] at this;omega
  have hm : N.log2≠0 := by
    have : 0<L := by omega
    intro hz;unfold L at this;rw [hz,Nat.log2_zero] at this;omega
  calc
    _ ≤ (2^(2^(J+1)))^(2^(k-1)) :=
      Nat.pow_le_pow_left (tree_base (L := L) hk (by omega)) _
    _ = 2^(2^L) := by rw [←Nat.pow_mul,←Nat.pow_add,show J+1+(k-1)=L by omega]
    _ ≤ N := by rw [←Nat.le_log2 hn,←Nat.le_log2 hm];exact Nat.le_refl _

theorem tree_closed_reach {s : State} {A : Int} {i N : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N) :
    4*treeDepth N*reach s A i ≤ N := by
  by_cases hk : 0<treeDepth N
  · exact scaled_reach h hn hi (tree_fits hk)
  simp [show treeDepth N=0 by omega]

theorem tree_closed_pair {s : State} {A B : Int} {i j N : Nat}
    (he : FreshSide s A) (hw : FreshSide (rotateState .south s) B)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    (4*treeDepth N-2)*(reach s A i+reach (rotateState .south s) B j)≤N := by
  by_cases hk : 0<treeDepth N
  · exact scaled_opposite he hw hn hi hj (tree_fits hk)
  simp [show treeDepth N=0 by omega]

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.tree_fits
#print axioms LangtonsAnt.FinitePassage.tree_closed_reach
#print axioms LangtonsAnt.FinitePassage.tree_closed_pair
