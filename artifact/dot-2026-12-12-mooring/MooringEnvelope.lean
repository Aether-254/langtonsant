import MooringLines

/-!
# The envelope for a prescribed number of stretches

The cost is the largest of seven affine minorants.
Attainment below means equality for an arithmetic split,
not realization by a physical ant.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def tariff (r m : Nat) :=
  max r (max (2*r-m) (max (3*r-3*m) (max (4*r-6*m)
    (max (5*r-12*m) (max (7*r-28*m) (11*r-80*m))))))

theorem cap {r m k : Nat} :
    tariff r m ≤ k ↔ ∀ b d, Line b d → b*r≤k+d*m := by
  simp only [tariff,Nat.max_le,Nat.sub_le_iff_le_add]
  constructor
  · intro h b d l
    cases l <;> omega
  intro h
  have a := h _ _ .one
  have b := h _ _ .two
  have c := h _ _ .three
  have d := h _ _ .four
  have e := h _ _ .five
  have f := h _ _ .seven
  have g := h _ _ .eleven
  omega

theorem Line.sum (l : Line b d) (ds : List Nat) :
    b*ds.sum≤(ds.map fee).sum+d*ds.length := by
  induction ds with
  | nil => simp
  | cons k ds ih =>
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
    have h := l.support k
    omega

theorem lower (ds : List Nat) : tariff ds.sum ds.length≤(ds.map fee).sum :=
  cap.mpr (fun _ _ l => l.sum ds)

theorem tight (l : Line b d) (ds : List Nat) (h : ∀ k∈ds, b*k=fee k+d) :
    (ds.map fee).sum=tariff ds.sum ds.length := by
  have eq : b*ds.sum=(ds.map fee).sum+d*ds.length := by
    induction ds with
    | nil => simp
    | cons k ds ih =>
      have v := h k (List.mem_cons_self)
      have w := ih (fun i g => h i (List.mem_cons_of_mem _ g))
      simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
      omega
  have a := cap.mp (Nat.le_refl (tariff ds.sum ds.length)) _ _ l
  have y := lower ds
  omega

#print axioms cap
#print axioms Line.sum
#print axioms lower
#print axioms tight
end LangtonsAnt.Foreland.Mooring
