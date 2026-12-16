import TideLayers

/-!
# At most two losses of ambient derivative overhead

The overhead is measured against the absolute lower bound d+i+1
for membership at positive derivative order i+1. It can vanish
already at the first derivative even on a hypothetical nonstandard
tape, in case the limiting threshold is exactly d+1.
-/
namespace LangtonsAnt.Pigment.Tide
open Strata
set_option maxHeartbeats 760000
variable {x : Stream} {d i j : Nat}

noncomputable def excess (x : Stream) (d i : Nat) := need x i-(d+i+1)

theorem balance (h : Minimal d x) (i : Nat) :
    need x i=d+i+1+excess x d i :=
  (Nat.add_sub_of_le (envelope h i).1).symm

theorem bound (h : Minimal d x) (i : Nat) : excess x d i≤2 := by
  have e := envelope h i
  have r := range h
  unfold excess
  omega

theorem next (h : Minimal d x) (i : Nat) :
    excess x d (i+1)≤excess x d i ∧ excess x d i≤excess x d (i+1)+1 := by
  have e := neighbor h i
  unfold excess
  omega

theorem falling (h : Minimal d x) (l : i≤j) : excess x d j≤excess x d i := by
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => exact Nat.le_refl _
  | succ _ ih => exact Nat.le_trans (next h _).1 ih

theorem two (h : Minimal d x) {k : Nat} (e : i<j) (f : j<k)
    (a : excess x d (i+1)<excess x d i) (b : excess x d (j+1)<excess x d j) :
    excess x d k=0 := by
  have u := bound h i
  have v := falling h (show i+1≤j from e)
  have w := falling h (show j+1≤k from f)
  omega

theorem stable (h : Minimal d x) :
    ∃ b≤2, ∃ N, ∀ i≥N, need x i=d+i+1+b := by
  let hit := fun b => ∃ j, excess x d j=b
  obtain ⟨b,⟨j,e⟩,lo⟩ := exists_first_nat hit ⟨_,0,rfl⟩
  refine ⟨b,e ▸ bound h j,j,?_⟩
  intro i l
  have v : excess x d i=b :=
    Nat.le_antisymm (Nat.le_trans (falling h l) (Nat.le_of_eq e))
      (Nat.le_of_not_lt (fun t => lo _ t ⟨i,rfl⟩))
  rw [balance h i,v]

theorem exact_start (h : Minimal d x) :
    (∀ i, need x i=d+i+1) ↔ crest x≤d+1 := by
  constructor
  · intro e
    have t := e 0
    rw [initial h] at t
    omega
  intro l i
  have b := envelope h i
  omega

theorem if_bad (h : Minimal d x) (a : ¬Standard x) :
    (crest x=d+1 ∨ crest x=d+2 ∨ crest x=d+3) ∧
    need x 0=crest x ∧ ∀ i, d+i+1≤need x i ∧ need x i≤crest x+i := by
  have u := nonstandard h a
  have v : max (crest x) (d+1)=crest x := by omega
  refine ⟨by omega,(initial h).trans v,fun i => ?_⟩
  simpa only [v] using envelope h i

#print axioms balance
#print axioms bound
#print axioms next
#print axioms falling
#print axioms two
#print axioms stable
#print axioms exact_start
#print axioms if_bad
end LangtonsAnt.Pigment.Tide
