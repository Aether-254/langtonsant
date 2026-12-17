import MooringSurplus

/-!
# Strict accounting loss per gratuitous interior cut

All quantities refer to the chosen interval of columns and
the actual active projections of the starting state in the
specified N-query window.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {ds : List Nat} {r : Nat}

theorem Chain.extra_count (q : Chain s N U ds) :
    ds.length = (plan (occupied s N) U ds.sum).length+(extras s N U ds).length := by
  induction ds generalizing U with
  | nil => rfl
  | cons k ds ih =>
    rw [Chain] at q
    have t := ih q.2.2
    rw [List.sum_cons,leading q.2.1 q.1,extras,knots]
    dsimp only
    by_cases g : ds=[]
    · rw [ite_eq_left g,g,List.sum_nil]
      split <;> rfl
    · rw [ite_eq_right g]
      have tm := length_le ds q.2.2.positive
      have tp := List.length_pos_iff.mpr g
      have z : plan (occupied s N) (U+k) ds.sum ≠ [] := fun h => by
        have := plan_empty.mp h
        omega
      rw [List.filter_cons]
      by_cases m : U+k ∈ occupied s N
      · rw [ite_eq_left m,ite_eq_right (by simp [m]),List.length_cons,List.length_cons]
        unfold extras at t
        omega
      rw [ite_eq_right m,ite_eq_left (by simp [m]),List.length_cons,List.length_cons]
      unfold extras at t
      cases e : plan (occupied s N) (U+k) ds.sum with
      | nil => contradiction
      | cons n ns =>
        rw [e,List.length_cons] at t
        rw [blend,List.length_cons]
        omega

theorem Chain.penalty (q : Chain s N s.pos.1 ds) (v : ds.sum=r) :
    let m := (extras s N s.pos.1 ds).length
    (ds.map fee).sum + m ≤ invoice s N r ∧
    invoice s N r ≤ (ds.map fee).sum + 80*m := by
  have p := q.extra_count
  rw [v] at p
  change ds.length=(gaps s N r).length+_ at p
  have y := q.loss v
  have z := (q.optimal v).1
  dsimp only
  omega

theorem Chain.best_iff (q : Chain s N s.pos.1 ds) (v : ds.sum=r) :
    (ds.map fee).sum=invoice s N r ↔ extras s N s.pos.1 ds=[] := by
  have e := q.penalty v
  dsimp only at e
  rw [←List.length_eq_zero_iff]
  omega

theorem Chain.canonical_iff (q : Chain s N s.pos.1 ds) (v : ds.sum=r) :
    ds=gaps s N r ↔ ∀ A∈knots s.pos.1 ds, A∈occupied s N := by
  rw [←(q.optimal v).2,q.best_iff v]
  constructor
  · intro y A h
    apply Classical.byContradiction
    intro m
    have a := extra_iff.mpr (show A∈knots s.pos.1 ds ∧ A∉occupied s N from ⟨h,m⟩)
    rw [y] at a; contradiction
  intro e
  cases h : extras s N s.pos.1 ds with
  | nil => rfl
  | cons j js =>
    have k : j∈extras s N s.pos.1 ds := by rw [h]; exact List.mem_cons_self
    have p := extra_iff.mp k
    exact False.elim (p.2 (e j p.1))

#print axioms Chain.extra_count
#print axioms Chain.penalty
#print axioms Chain.best_iff
#print axioms Chain.canonical_iff
end LangtonsAnt.Foreland.Mooring
