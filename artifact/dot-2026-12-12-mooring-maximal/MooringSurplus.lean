import MooringMaximal

/-!
# The discarded cuts are exactly inactive columns

For any valid split, the interior cuts of the canonical
split are just its active interior cuts. Count the other
cuts directly on the original board.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {ds : List Nat} {A : Int}

theorem Chain.below (q : Chain s N U ds) (e : A∈knots U ds) : A<U+ds.sum := by
  induction ds generalizing U with
  | nil => simp [knots] at e
  | cons k ds ih =>
    rw [Chain] at q
    rw [knots] at e
    rw [List.sum_cons,Int.natCast_add,←Int.add_assoc]
    split at e
    · contradiction
    next ne =>
      rcases List.mem_cons.mp e with y|y
      · have z := length_le ds q.2.2.positive
        have p : 0<ds.length := List.length_pos_iff.mpr ne
        omega
      exact ih q.2.2 y

theorem Chain.passes (q : Chain s N U ds) (a : A∈occupied s N)
    (l : U<A) (u : A<U+ds.sum) : A∈knots U ds := by
  induction ds generalizing U with
  | nil => rw [List.sum_nil] at u; omega
  | cons k ds ih =>
    rw [Chain] at q
    rw [List.sum_cons,Int.natCast_add,←Int.add_assoc] at u
    have h : U+k≤A := by
      obtain ⟨t,w,g,e⟩ := occupied_iff.mp a
      exact Int.le_of_not_gt fun y => q.2.1 t w g (by omega) (by omega)
    have ne : ds≠[] := by
      intro m; rw [m,List.sum_nil] at u; omega
    rw [knots,ite_eq_right ne]
    by_cases v : A=U+k
    · exact List.mem_cons.mpr (.inl v)
    exact List.mem_cons.mpr (.inr (ih q.2.2 (by omega) u))

theorem Chain.active_knots (q : Chain s N U ds) :
    A ∈ knots U (plan (occupied s N) U ds.sum) ↔
      A ∈ knots U ds ∧ A ∈ occupied s N := by
  rw [plan_iff]
  exact ⟨fun ⟨a,l,u⟩ => ⟨q.passes a l u,a⟩,
    fun ⟨e,a⟩ => ⟨a,q.above _ e,q.below e⟩⟩

def extras (s : State) (N : Nat) (U : Int) (ds : List Nat) :=
  (knots U ds).filter (fun A => decide (A∉occupied s N))

theorem extra_iff :
    A∈extras s N U ds ↔ A∈knots U ds ∧ A∉occupied s N := by
  simp only [extras,List.mem_filter,decide_eq_true_eq]

#print axioms Chain.below
#print axioms Chain.passes
#print axioms Chain.active_knots
#print axioms extra_iff
end LangtonsAnt.Foreland.Mooring
