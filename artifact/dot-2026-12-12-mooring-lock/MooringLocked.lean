import MooringLock

/-!
# Every active initial site is forced into a distinct interior column

No change to the path is made. Deleting a site from a
list of witnesses would leave too few distinct columns;
hence no site can be out of the interval or share its
projection with another active site.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {c : Nat} {u z : Point}

theorem irreplaceable (p : i≤N) (q : j≤N) (v : (active s N).length≤c)
    (w : WindowLock s i j N c) (h : u∈active s N) :
    ¬ ListsColumns s i j N ((active s N).erase u) := by
  intro a
  have y := lock_cost p q v w a
  rw [List.length_erase_of_mem h] at y
  have e := List.length_pos_of_mem h
  omega

theorem interior (p : i≤N) (q : j≤N) (v : (active s N).length≤c)
    (w : WindowLock s i j N c) (h : u∈active s N) : Inner s i j u.1 := by
  apply Classical.byContradiction
  intro g
  apply irreplaceable p q v w h
  intro t e f
  have m : t≠u := by intro eq; exact g (eq ▸ f)
  exact ⟨t,(List.mem_erase_of_ne m).mpr e,rfl⟩

theorem distinct_x (p : i≤N) (q : j≤N) (v : (active s N).length≤c)
    (w : WindowLock s i j N c) (hu : u∈active s N) (hz : z∈active s N)
    (e : u.1=z.1) : u=z := by
  apply Classical.byContradiction
  intro g
  apply irreplaceable p q v w hz
  intro t y _
  by_cases m : t=z
  · exact ⟨u,(List.mem_erase_of_ne g).mpr hu,by rw [m,e]⟩
  exact ⟨t,(List.mem_erase_of_ne m).mpr y,rfl⟩

theorem all_used {ps : List Point} (p : i≤N) (q : j≤N)
    (g : ∀ t, s.board t=true → t∈ps) (v : ps.length≤c)
    (w : WindowLock s i j N c) :
    ps.length=c ∧ (∀ t, t∈ps ↔ t∈active s N) := by
  have e : active s N ⊆ ps := fun t h => g t (active_iff.mp h).2
  have h := (simple s N).1.length_le_of_subset e
  have b := (lock_eq p q (Nat.le_trans h v) w).2.2.2
  refine ⟨by omega,fun t => ⟨?_,fun y => e y⟩⟩
  intro y
  apply Classical.byContradiction
  intro m
  have z : active s N ⊆ ps.erase t := by
    intro r k
    exact (List.mem_erase_of_ne (show r≠t by intro a; exact m (a ▸ k))).mpr (e k)
  have d := (simple s N).1.length_le_of_subset z
  rw [List.length_erase_of_mem y] at d
  have f := List.length_pos_of_mem y
  omega

#print axioms irreplaceable
#print axioms interior
#print axioms distinct_x
#print axioms all_used
end LangtonsAnt.Foreland.Mooring
