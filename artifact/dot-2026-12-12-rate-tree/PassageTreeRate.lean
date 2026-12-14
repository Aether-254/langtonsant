import PassageDeficit
import PassageQuiet

/-!
# Adaptive finite charge using the per-depth tree bounds

Every stopping depth k is allowed. The explicit loss is the sum of
actual deficits from levels 1 through k, bounded by iterated integer
square roots. The second estimate budgets both sides simultaneously.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

private theorem FreshSide.inventory {s : State} {A : Int} {N i : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N) (k : Nat) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ X∈xs, A≤X) ∧
      (k+1)*max (reach s A i) (reach s A N)≤total s N xs+deficit N k := by
  let W := max (reach s A i) (reach s A N)
  let xs := (List.range W).map fun j : Nat => A+j
  have hx : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hc : ∀ X∈xs, A≤X ∧ ∃ t≤N, X≤(run s t).pos.1 := by
    intro X he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have ht := List.mem_range.mp hj
    unfold W reach at ht
    refine ⟨by omega,?_⟩
    by_cases h' : A+j≤(run s i).pos.1
    · exact ⟨i,hi,h'⟩
    exact ⟨N,Nat.le_refl _,by omega⟩
  refine ⟨xs,hx,fun X hX => (hc X hX).1,?_⟩
  have hh := paid h.west h.white (h.distinct hn) (Nat.le_refl N) hx hc k
  simpa only [xs,W,List.length_map,List.length_range] using hh

private theorem expense {k r e n d : Nat}
    (he : (k+1)*r ≤ e+d) (hf : 4*e≤n+1+2*r) : (4*k+2)*r≤n+1+4*d := by
  rw [Nat.succ_mul] at he
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem tree_reach {s : State} {A : Int} {N i : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N) (k : Nat) :
    (4*k+2)*reach s A i ≤ N+1+4*deficit N k := by
  obtain ⟨xs,hx,ha,he⟩ := h.inventory hn hi k
  have hf := clipped_flux (s := s) N hx ha
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) (expense he ?_)
  split at hf <;> omega

theorem tree_opposite {s : State} {A B : Int} {N i j : Nat}
    (he : FreshSide s A) (hw : FreshSide (rotateState .south s) B)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) (k : Nat) :
    (4*k+2)*(reach s A i+reach (rotateState .south s) B j)≤N+1+8*deficit N k := by
  obtain ⟨xs,hx,ha,hh⟩ := he.inventory hn hi k
  obtain ⟨ys,hy,hb,hg⟩ := hw.inventory (fun h => hn h.pullback) hj k
  have hsep : 2≤A+B := by
    have h1 := he.west
    have h2 : -s.pos.1<B := hw.west
    omega
  have ht := opposite_flux s hsep N hx hy ha hb
  let W := max (reach s A i) (reach s A N)+
    max (reach (rotateState .south s) B j) (reach (rotateState .south s) B N)
  have hm : (k+1)*W ≤ total s N xs+total (rotateState .south s) N ys + 2*deficit N k := by
    unfold W;rw [Nat.mul_add];omega
  have hd := expense (n := N) hm (by unfold W;omega)
  rw [←Nat.mul_assoc] at hd
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show _≤W by unfold W;omega)) hd

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.tree_reach
#print axioms LangtonsAnt.FinitePassage.tree_opposite
