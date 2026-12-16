import DinghyBox
import DinghyPrices

/-!
# Price, first discrepancy and active count on nested supports

The four-mark intermediate is used as an exact-cost witness,
not assumed to share the five-mark orbit's highway.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Ledger Strata
set_option maxHeartbeats 810000

theorem last_increment :
    Match edited middle 222 ∧ readColor edited.toState 222=true ∧
      readColor middle.toState 222=false := by
  refine switch (p:=(2,6)) (q:=(2,6)) rfl rfl flight.2.2.2.2.1
    flight.2.2.2.2.1.2 ?_ (by decide) (by decide)
  intro p h _
  change p∈middle.black ↔ p∈middle.black++[(2,6)]
  simp [h]

theorem first_increment :
    Match source middle 132 ∧ readColor source.toState 132=false ∧
      readColor middle.toState 132=true := by
  have m : Match edited middle 132 :=
    ⟨rfl,rfl,shorten last_increment.1.reads (by decide)⟩
  exact ⟨flight.1.trans m,flight.2.1,
    (last_increment.1.reads 132 (by decide)).trans flight.2.2.1⟩

def firstFour := firstThree++[((5,3),132)]

theorem partial_schedule : Schedule middle firstFour := by
  refine ⟨rfl,by decide,?_⟩
  intro z m
  rcases List.mem_append.mp m with h|h
  · apply before_match first_increment.1 (start.all z h)
    simp only [firstThree,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  obtain rfl := List.mem_singleton.mp h
  exact before_match last_increment.1 flight.2.2.2.1 (by decide)

theorem intermediate :
    Minimal 4 (trace middle) ∧ (∀ n, Covered middle n ↔ 133≤n) ∧
    ∀ n, price (trace middle) n=price (trace source) n+debit n 132 := by
  have z (n : Nat) : Covered middle n ↔ 133≤n := by
    rw [partial_schedule.full]
    simp only [firstFour,firstThree,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have a : Quay.Live middle := ⟨partial_schedule.distinct,133,(z 133).mpr (by decide)⟩
  refine ⟨a.min,z,?_⟩
  intro n
  rw [partial_schedule.cost,start.cost]
  simp only [firstFour,firstThree,List.cons_append,List.nil_append,fee,empty]
  omega

theorem separate_time (n : Nat) :
    (Fuse.Same middle.toState source.toState n ↔ n≤132) ∧
    (Fuse.Same edited.toState middle.toState n ↔ n≤222) := by
  have a := first_increment
  have b := last_increment
  refine ⟨⟨?_,shorten a.1.reads⟩,⟨?_,fun l i k => (b.1.reads i (by omega)).symm⟩⟩
  · intro h
    exact Nat.le_of_not_lt fun k => by
      have v := h 132 k
      rw [a.2.1,a.2.2] at v;contradiction
  intro h
  exact Nat.le_of_not_lt fun k => by
    have v := h 222 k
    rw [b.2.1,b.2.2] at v;contradiction

#print axioms last_increment
#print axioms first_increment
#print axioms partial_schedule
#print axioms intermediate
#print axioms separate_time
end LangtonsAnt.Pigment.Dinghy
