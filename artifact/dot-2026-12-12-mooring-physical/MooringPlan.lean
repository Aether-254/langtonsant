import MooringChain

/-!
# Extract the exact active-column gaps

A right-to-left scan produces one stretch per gap, splitting at
every strictly interior supplied column. Endpoints are never
charged as interior cuts. The algorithm ignores order and duplicates.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def extend : List Nat → List Nat
  | [] => [1]
  | n::ds => (n+1)::ds

def plan (xs : List Int) (U : Int) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let ds := plan xs (U+1) n
    if U+1∈xs then 1::ds else extend ds

def knots (U : Int) : List Nat → List Int
  | [] => []
  | n::ds => if ds=[] then [] else (U+n)::knots (U+n) ds

theorem extent (xs : List Int) (U : Int) (n : Nat) : (plan xs U n).sum=n := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    have eq (ds : List Nat) : (extend ds).sum=ds.sum+1 := by
      cases ds <;> simp only [extend,List.sum_cons,List.sum_nil] <;> omega
    rw [plan]
    split
    · rw [List.sum_cons,ih,Nat.add_comm]
    rw [eq,ih]

theorem plan_empty : plan xs U n=[] ↔ n=0 := by
  constructor
  · intro g
    have h := extent xs U n
    rw [g,List.sum_nil] at h
    exact h.symm
  rintro rfl
  rfl

theorem push (U : Int) (ds : List Nat) :
    knots U (extend ds)=knots (U+1) ds := by
  cases ds with
  | nil => rfl
  | cons n ds =>
    rw [extend,knots,knots,show U+((n+1:Nat):Int)=U+1+n by omega]

theorem plan_iff {A : Int} :
    A∈knots U (plan xs U n) ↔ A∈xs ∧ U<A ∧ A<U+n := by
  induction n generalizing U with
  | zero => simp [plan,knots];omega
  | succ n ih =>
    rw [plan]
    split
    next h =>
      rw [knots]
      split
      next e =>
        have z := plan_empty.mp e
        exact iff_of_false (List.not_mem_nil) (fun y => by omega)
      next e =>
        have z : n≠0 := fun y => e (plan_empty.mpr y)
        rw [List.mem_cons,show ((1:Nat):Int)=1 by rfl,ih]
        by_cases k : A=U+1
        · rw [k]
          exact iff_of_true (.inl rfl) ⟨h,by omega,by omega⟩
        rw [or_iff_right k,and_congr_right_iff]
        intro _;omega
    next h =>
      rw [push,ih]
      by_cases k : A=U+1
      · rw [k];simp [h]
      rw [and_congr_right_iff]
      intro _;omega

#print axioms extent
#print axioms plan_empty
#print axioms push
#print axioms plan_iff
end LangtonsAnt.Foreland.Mooring
