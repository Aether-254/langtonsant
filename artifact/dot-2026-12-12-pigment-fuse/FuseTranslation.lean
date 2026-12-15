import FuseImmediate

/-!
# The immediate 104-step word and translation

Read-periodicity from time zero plus eventual standardness fixes
the initial cyclic phase already. Conversely, matching a canonical
stream at a normalized pose gives translation from time zero.
-/
namespace LangtonsAnt.Pigment.Fuse
open Seal Dial
set_option maxHeartbeats 0
variable {f : FiniteState} {s : State} {i : Fin 104} {b : Board}

def Periodic (s : State) : Prop := ∀ k, readColor s (k+104)=readColor s k

theorem Signal.periodic (h : Signal s i) : Periodic s := by
  intro k
  rw [h,h]
  unfold hue certifiedColor
  rw [show (i.val+(k+104)+2)%104=(i.val+k+2)%104 by omega]

theorem immediate (cycle : Periodic s) (hs : EventuallyStandard s) : ∃ i, Signal s i := by
  obtain ⟨T,v,_,h⟩ := hs
  have q (n m : Nat) : readColor s (n+104*m)=readColor s n := by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,cycle,ih]
  let i : Fin 104 := ⟨(104-((T+2)%104))%104,by omega⟩
  refine ⟨i,?_⟩
  intro k
  have e := h.2 (k+104*T-T)
  rw [show T+(k+104*T-T)=k+104*T by omega,q,standardColor_eq_certifiedColor] at e
  rw [e]
  unfold hue certifiedColor
  rw [show (k+104*T-T)%104=(i.val+k+2)%104 by unfold i;simp only;omega]

theorem Reads.pose (h : Reads i b) (k : Nat) :
    (run (Dial.candidate i b) k).pos=(run root (i.val+k)).pos ∧
    (run (Dial.candidate i b) k).dir=(run root (i.val+k)).dir := by
  have a : Same (Dial.candidate i b) (face i) k := by
    intro n _
    rw [h n]
    unfold readColor
    rw [face,←run_add]
    exact (root_track.reads _).symm
  obtain ⟨x,y,_⟩ := route (face_pose i).1.symm (face_pose i).2.1.symm a
  rw [face,←run_add] at x y
  exact ⟨x,y⟩

theorem Reads.highway (h : Reads i b) :
    HighwayFrom (Dial.candidate i b) 0 104 (2,-2) := by
  intro n _
  have e := h.pose (n+104)
  have a := h.pose n
  obtain ⟨x,d⟩ := root_track.next.1.follows (i.val+n)
  rw [root_next] at x
  rw [show i.val+(n+104)=104+(i.val+n) by omega,run_add root 104] at e
  rw [e.1,e.2,a.1,a.2,x,d,(placed root_track root_start _).1,(placed root_track root_start _).2]
  refine ⟨?_,rfl⟩
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem bare_highway (i : Fin 104) : HighwayFrom (bare i).toState 0 104 (2,-2) :=
  (base_reads i).highway

theorem Signal.highway (h : Signal f.toState i) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom f.toState 0 104 v := by
  obtain ⟨r,v,ps,_,e⟩ := normalize f i
  have a := h.change r v
  rw [e] at a
  have t : Reads i (black ps) := a
  have q : HighwayFrom (translate v (rotateState r f.toState)) 0 104 (2,-2) := by
    rw [e];exact t.highway
  have z := q.translate (negPoint v)
  rw [translate_add,show addPoint (negPoint v) v=(0,0) by simp [addPoint,negPoint];omega,
    translate_zero] at z
  have y := z.rotate (inverseRotation r)
  rw [rotateState_inverse] at y
  exact ⟨_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],y⟩

#print axioms Signal.periodic
#print axioms immediate
#print axioms Reads.pose
#print axioms Reads.highway
#print axioms bare_highway
#print axioms Signal.highway
end LangtonsAnt.Pigment.Fuse
