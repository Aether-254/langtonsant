import PassageTreeRate

/-!
# A small exact-integer optimizer

Take the minimum over a finite menu of depths, keeping the earlier
closed-form envelope too. This avoids guessing a stopping depth and
never weakens the earlier estimate. The bound is computable from the
window length alone; it does not enumerate trajectories.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

/-- Weight w=4 for one directional depth, w=8 for a combined axis. -/
def menu (N w : Nat) : Nat → Nat
  | 0 => (N+1)/2
  | k+1 => min (menu N w k) ((N+1+w*deficit N (k+1))/(4*(k+1)+2))

def adaptive (N w : Nat) : Nat :=
  min (menu N w (N.log2.log2+1)) (if 0<recordCharge N then N/recordCharge N else N)

def headLimit (N : Nat) := adaptive N 4
def axisLimit (N : Nat) := adaptive N 8

theorem adaptive_le {N w : Nat} (hp : 0<recordCharge N) :
    adaptive N w ≤ N/recordCharge N := by
  rw [adaptive,ite_eq_left hp]
  exact Nat.min_le_right _ _

theorem menu_le {N w k K : Nat} (hk : k≤K) :
    menu N w K≤(N+1+w*deficit N k)/(4*k+2) := by
  induction hk with
  | refl =>
    cases k with
    | zero => simp [menu,deficit]
    | succ k => rw [menu];exact Nat.min_le_right _ _
  | step _ ih =>
    rw [menu];exact Nat.le_trans (Nat.min_le_left _ _) ih

private theorem adaptive_sound {N w r : Nat} (hc : recordCharge N*r≤N)
    (h : ∀ k, (4*k+2)*r ≤ N+1+w*deficit N k) : r≤adaptive N w := by
  have hi (k : Nat) : r≤menu N w k := by
    induction k with
    | zero =>
      have hz := h 0
      simp only [deficit,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hz
      rw [menu];omega
    | succ k ih =>
      rw [menu]
      refine Nat.le_min.mpr ⟨ih,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [Nat.mul_comm]
      exact h _
  unfold adaptive
  refine Nat.le_min.mpr ⟨hi _,?_⟩
  split
  · next hp => rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm];exact hc
  · have hh := hi 0;rw [menu] at hh;omega

theorem adaptive_reach {s : State} {A : Int} {N i : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N) :
    reach s A i ≤ headLimit N :=
  adaptive_sound (charged_reach h.west h.white (h.distinct hn) hi) (tree_reach h hn hi)

theorem adaptive_opposite {s : State} {A B : Int} {N i j : Nat}
    (he : FreshSide s A) (hw : FreshSide (rotateState .south s) B)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    reach s A i+reach (rotateState .south s) B j≤axisLimit N :=
  adaptive_sound (opposite_records he hw hn hi hj) (tree_opposite he hw hn hi hj)

theorem adaptive_box {s : State} {R N i : Nat}
    (h : SeedBox s R) (hn : ¬Witnessed s N) (hi : i≤N) :
    boxRadius (run s i).pos ≤ R+headLimit N := by
  obtain ⟨r,hr⟩ := direction_of_box (run s i).pos
  obtain ⟨hs,hw⟩ := h.fresh r
  have he := adaptive_reach (s := rotateState r s) (A := (R:Int)+1) ⟨hs,hw⟩
    (fun hh => hn hh.pullback) hi
  unfold reach at he
  rw [rotate_run] at he
  change ((rotatePoint r (run s i).pos).1+1-(R+1)).toNat ≤ _ at he
  omega

theorem adaptive_trigger {s : State} {R N i : Nat}
    (h : SeedBox s R) (hi : i≤N) (hf : R+headLimit N < boxRadius (run s i).pos) :
    Witnessed s N :=
  Classical.byContradiction (fun hn => Nat.not_le.mpr hf (adaptive_box h hn hi))

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.adaptive_le
#print axioms LangtonsAnt.FinitePassage.menu_le
#print axioms LangtonsAnt.FinitePassage.adaptive_reach
#print axioms LangtonsAnt.FinitePassage.adaptive_opposite
#print axioms LangtonsAnt.FinitePassage.adaptive_box
#print axioms LangtonsAnt.FinitePassage.adaptive_trigger
