import InletLast

/-!
# Exact receipt at a record

Three colors are forced outright. A fourth reports whether
(−2,0) has already been seen; the fifth is the third-last
heading, encoded by the forced east departure.
-/
namespace LangtonsAnt.Pigment.Inlet
open Bight (Rear)
set_option maxHeartbeats 750000
variable {s : State} {n i : Nat} {p : Point}

theorem other (a : p≠(run s i).pos) :
    (run s (i+1)).board p=(run s i).board p := flip_other _ a

theorem self_read (a : (run s i).pos=p) :
    (run s (i+1)).board p=(!(readColor s i)) := by
  rw [←a]
  exact flip_same _ _

theorem Arrival.not_seen (e : Arrival s (n+3)) : (run s (n+3)).board (0,-1)=false := by
  rw [board_unchanged_of_avoids]
  · exact e.clean _ (by decide)
  intro i l p
  by_cases b : i=n+2
  · rw [b,e.back_one.1] at p;contradiction
  have w := e.one (i:=i) (by omega)
  rw [p] at w
  exact (by decide : ¬weight ((0,-1):Point)< -1) w

theorem Arrival.automatic (e : Arrival s (n+3)) :
    (run s (n+3)).board (0,-1)=false ∧
    (run s (n+3)).board (-1,-1)=false ∧
    (run s (n+3)).board (-1,0)=true := by
  refine ⟨e.not_seen,?_,?_⟩
  · rw [other (by rw [e.back_one.1];decide),self_read e.back_two.1,e.first_pair.1]
    rfl
  rw [self_read e.back_one.1,e.first_pair.2];rfl

theorem Arrival.neighbor (e : Arrival s (n+3)) :
    (run s (n+3)).board (-2,0)=true ↔ ∃ i<n+1, (run s i).pos=(-2,0) := by
  rw [other (by rw [e.back_one.1];decide),other (by rw [e.back_two.1];decide)]
  exact e.ink (by omega) (by decide)

theorem Arrival.branch (e : Arrival s (n+3)) :
    (run s (n+3)).board (-2,-1)=true ↔ (run s n).dir=.north := by
  rw [other (by rw [e.back_one.1];decide),other (by rw [e.back_two.1];decide),
    self_read e.back_three.1]
  have d := turn_into s n
  rw [e.back_two.2] at d
  cases h : (run s n).dir <;> cases b : readColor s n <;>
    rw [h,b] at d <;> first | contradiction | decide

theorem Arrival.receipt (e : Arrival s (n+3)) :
    Rear (run s (n+3)).board ↔
      (∃ i<n+1, (run s i).pos=(-2,0)) ∧ (run s n).dir=.north := by
  obtain ⟨w,x,y⟩ := e.automatic
  rw [Rear,and_iff_right w,and_iff_right x,and_iff_right y,e.neighbor,e.branch]

#print axioms Arrival.not_seen
#print axioms Arrival.automatic
#print axioms Arrival.neighbor
#print axioms Arrival.branch
#print axioms Arrival.receipt
end LangtonsAnt.Pigment.Inlet
