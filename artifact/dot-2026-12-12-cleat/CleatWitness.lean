import CleatCount
import MastWindow

/-!
# Every charged endpoint supplies a SILL receiver

The endpoint itself is the witnessed first east record.
Existence of such a record is a finite-window statement. The
edited conclusion does not classify the original trajectory.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem Ends.receiver (a : Ends f r t k j) (z : High f t r o) (h : k=10 ∨ k=18) :
    ∃ p, t+10≤j ∧ Bight.level r o+2≤Bight.level r p ∧
      Record f.toState j r p ∧ Sill.Vacant f.toState j r p := by
  obtain ⟨i,x,y,g,b,l⟩ := a
  have c : Bight.level r o≤Bight.level r x := by
    by_cases u : t=i
    · rw [←z.site.endAt,←b.first.site.endAt,u];omega
    have q := b.first.site.past t (by omega)
    rw [z.site.endAt] at q;omega
  have u := b.rise
  exact ⟨y,by omega,by omega,b.last,(Mast.frontier b (by omega)).2.2.mpr (by omega)⟩

theorem witness (a : 0<count f r t k v) (z : High f t r o) (h : k=10 ∨ k=18) :
    ∃ j p, t+10≤j ∧ j≤v ∧ Bight.level r o+2≤Bight.level r p ∧
      Record f.toState j r p ∧ Sill.Vacant f.toState j r p := by
  obtain ⟨j,l,m⟩ := positive.mp a
  obtain ⟨p,b,c,d,e⟩ := m.receiver z h
  exact ⟨j,p,b,l,c,d,e⟩

theorem count_zero (z : High f t r o) (h : k=10 ∨ k=18)
    (b : ∀ j p, Bight.level r o+2≤Bight.level r p → Record f.toState j r p →
      ¬Sill.Vacant f.toState j r p) : count f r t k v=0 := by
  apply Nat.eq_zero_of_not_pos
  intro a
  obtain ⟨j,p,_,_,l,m,w⟩ := witness a z h
  exact b j p l m w

#print axioms Ends.receiver
#print axioms witness
#print axioms count_zero
end LangtonsAnt.Pigment.Cleat
