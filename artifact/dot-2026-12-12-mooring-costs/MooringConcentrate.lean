import MooringMargin

/-!
# The largest placement price at fixed length and cut count

Reserve one unit in every positive stretch. Concentrating
all remaining units in one stretch maximizes the fee. The
price deficit controls the number of non-unit stretches.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def big : List Nat → Nat
  | [] => 0
  | k::ds => if 1<k then big ds+1 else big ds

def peak (r m : Nat) := m + margin (r-m)

variable {ds : List Nat} {r m : Nat}

theorem big_zero (p : ∀ j∈ds, 0<j) : big ds=0 ↔ ds.sum=ds.length := by
  induction ds with
  | nil => exact iff_of_true rfl rfl
  | cons k ds ih =>
    rw [List.forall_mem_cons] at p
    have e := ih p.2
    have h := length_le ds p.2
    rw [big,List.sum_cons,List.length_cons]
    split <;> omega

theorem concentrate (p : ∀ j∈ds, 0<j) :
    (ds.map fee).sum + (big ds-1) ≤ peak ds.sum ds.length ∧
    peak ds.sum ds.length ≤ (ds.map fee).sum + 70*(big ds-1) := by
  induction ds with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons k ds ih =>
    rw [List.forall_mem_cons] at p
    have e := ih p.2
    have h := length_le ds p.2
    have a := big_zero p.2
    unfold peak at e ⊢
    rw [List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,big,
      show k+ds.sum-(ds.length+1)=k-1+(ds.sum-ds.length) by omega]
    split
    next hk =>
      have w := margin_eq (k-1)
      rw [Nat.sub_add_cancel p.1] at w
      by_cases g : ds.sum=ds.length
      · rw [g,Nat.sub_self,margin_zero] at e
        simp only [g,Nat.sub_self,Nat.add_zero]
        omega
      have x := margin_strict (show 0<k-1 by omega) (show 0<ds.sum-ds.length by omega)
      have y := margin_ceiling (k-1) (ds.sum-ds.length)
      omega
    next hk =>
      rw [show k=1 by omega,Nat.sub_self,Nat.zero_add,show fee 1=1 by decide]
      omega

theorem Split.price (q : Split r m ds) :
    (ds.map fee).sum + (big ds-1) ≤ peak r m ∧
    peak r m ≤ (ds.map fee).sum + 70*(big ds-1) := by
  obtain ⟨rfl,rfl,p⟩ := q
  exact concentrate p

theorem Split.dearest (q : Split r m ds) :
    (ds.map fee).sum=peak r m ↔ big ds≤1 := by
  have t := q.price
  omega

#print axioms big_zero
#print axioms concentrate
#print axioms Split.price
#print axioms Split.dearest
end LangtonsAnt.Foreland.Mooring
