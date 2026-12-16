import CairnRecord
import CairnStamp

/-!
# A complete unbounded-side obstruction

For any fixed escaping diagonal, every high enough eligible level
has a record and, conditionally, the same three-visit toll. A single
side suffices globally. The fee for one increment is paid between
its two records, so different increments do not use the same visits.
-/
namespace LangtonsAnt.Pigment.Cairn
open Palette Inlet Sill
open Buoy (place)
set_option maxHeartbeats 800000
variable {s : State} {f : FiniteState} {r : Direction} {t u n i : Nat} {o p : Point}

theorem Unbounded.paid (v : Unbounded f.toState r) (a : ¬Quay.Direct f 2) :
    ∃ N : Nat, ∀ n≥N, ∃ t o, Bight.level r o=height f.toState r n ∧
      Record f.toState t r o ∧ Toll f.toState t r o := by
  obtain ⟨K,b⟩ := toll a
  refine ⟨K+norm f.pos+1,?_⟩
  intro n h
  obtain ⟨t,o,d,z⟩ := v.record n (by change norm f.pos<n;omega)
  refine ⟨t,o,d,z,b t r o ?_ z⟩
  rw [d]
  have p := phase f.toState r
  unfold height;omega

theorem ladder (a : ¬Quay.Direct f 2) :
    ∃ (r : Direction) (c : Int) (N : Nat), (c=0 ∨ c=1) ∧
      ∀ n≥N, ∃ t o, Bight.level r o=2*(n:Int)+c ∧
        Record f.toState t r o ∧ Toll f.toState t r o := by
  obtain ⟨r,v⟩ := unbounded f.toState
  obtain ⟨N,e⟩ := v.paid a
  exact ⟨r,bit f.toState r,N,phase ..,e⟩

theorem in_span (z : Record s t r o) (d : Bight.level r o=Bight.level r p)
    (x : (run s i).pos=p) : t≤i := by
  apply Nat.le_of_not_gt
  intro h
  have a := z.past i h
  rw [x,d] at a;omega

theorem segment (z : Record s t r o) (b : Toll s u r p)
    (d : Bight.level r p=Bight.level r o+2) :
    ∃ i j, t≤i ∧ t≤j ∧ i<u-2 ∧ j<u-2 ∧ i≠j ∧
      (run s i).pos=(run s (u-2)).pos ∧
      (run s j).pos≠(run s i).pos ∧
      Bight.level r (run s i).pos=Bight.level r o ∧
      Bight.level r (run s j).pos=Bight.level r o := by
  obtain ⟨i,h,q,_⟩ := b.onceBefore
  obtain ⟨x,_,v,j,l,w,_⟩ := b.distinct
  have y : Bight.level r o=Bight.level r (pivot r p) := by rw [pivot_height];omega
  have g : Bight.level r o=Bight.level r (place r p (cell x)) := by
    have k : weight (cell x)= -2 := by simp only [cell,weight];omega
    rw [Bight.shifted,k];omega
  refine ⟨i,j,in_span z y q,in_span z g w,h,l,?_,q.trans b.center.symm,?_,?_,?_⟩
  · intro e;rw [e,w] at q;exact v q
  · rw [w,q];exact v
  · rw [q];exact y.symm
  rw [w];exact g.symm

#print axioms Unbounded.paid
#print axioms ladder
#print axioms in_span
#print axioms segment
end LangtonsAnt.Pigment.Cairn
