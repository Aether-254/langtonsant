import SpanRayFinal

/-!
# Radius restrictions on a putative cyclic phase

A phase is possible in a box only when all its mandatory black sites
fit. This test uses the initial head as the center, but no coordinate
of the actual state need be given to the color observer.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse SpanRay Meter
set_option maxHeartbeats 0
variable {s : State} {R : Nat} {i : Fin 104} {p q : Point}

instance (q : Point) (R : Nat) (p : Point) : Decidable (Near q R p) := by
  unfold Near;infer_instance

def Fits (i : Fin 104) (R : Nat) : Prop := ∀ p∈mask i, Near (point i) R p

instance (i : Fin 104) (R : Nat) : Decidable (Fits i R) := by
  unfold Fits;infer_instance

def capacity (i : Fin 104) : Nat :=
  let values : List Nat :=
    [5,5,4,5,5,5,4,4,3,3,4,4,3,4,4,4,3,3,3,3,4,4,4,3,4,4,
     3,3,4,4,5,5,5,4,5,5,6,6,5,5,4,4,5,5,6,6,7,7,6,6,5,5,
     4,4,4,4,5,5,4,4,4,4,5,5,6,6,5,5,4,4,4,4,5,5,6,6,7,7,
     6,6,5,5,4,4,3,3,4,4,5,5,6,6,5,5,6,6,5,5,6,6,5,5,6,6]
  values[i.val]?.getD 0

def CapacityOK : Prop := ∀ i : Fin 104,
  3≤capacity i ∧ Fits i (capacity i) ∧ ¬Fits i (capacity i-1)

theorem fits_mono {U : Nat} (h : Fits i R) (l : R≤U) : Fits i U := by
  intro p m
  have a := h p m
  unfold Near at a ⊢
  omega

theorem fits_iff (c : CapacityOK) : Fits i R ↔ capacity i≤R := by
  obtain ⟨_,good,bad⟩ := c i
  constructor
  · intro h
    by_cases e : capacity i≤R
    · exact e
    exact (bad (fits_mono h (by omega))).elim
  exact fits_mono good

theorem necessary (box : Bounded s R) (h : Signal s i) : Fits i R := by
  obtain ⟨r,v,b,e⟩ := SpanRay.normalize s i
  have old := box.change r v
  have w := h.change r v
  rw [e] at old w
  have a : Reads i b := w
  intro p m
  exact old p ((reads_iff.mp a p (mem_mask.mp m).1).mpr m)

theorem minimum (c : CapacityOK) (box : Bounded s R) (h : Immediate s) : 3≤R := by
  obtain ⟨i,w⟩ := h
  exact Nat.le_trans (c i).1 ((fits_iff c).mp (necessary box w))

def budget : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 => 131
  | 4 => 214
  | 5 => 307
  | n => horizon n

def radii : List Nat := [3,4,5,6]

theorem small : R∈radii ↔ 3≤R ∧ R≤6 := by
  simp only [radii,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem positive (r : R∈radii) : 131≤budget R := by
  simp only [radii,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl <;> decide

theorem large (r : 7≤R) : budget R=horizon R := by
  obtain ⟨a,rfl⟩ : ∃ a, R=a+7 := ⟨R-7,by omega⟩
  rfl

theorem tiny (r : R≤2) : budget R=0 := by
  have e : R=0 ∨ R=1 ∨ R=2 := by omega
  rcases e with rfl|rfl|rfl <;> rfl

#print axioms fits_iff
#print axioms necessary
#print axioms minimum
#print axioms positive
#print axioms large
#print axioms tiny
end LangtonsAnt.Pigment.Pocket
