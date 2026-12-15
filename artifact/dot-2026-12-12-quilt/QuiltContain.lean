import QuiltLoop
import CalyxSquare
import OrchidSimple

/-!
# An exact Boolean containment matrix inside physical words

A true lower address with a false upper reply forces a return
to its second query with the forbidden same bit. The inner arms
are compatible whenever the enclosing word is physical.
-/
namespace LangtonsAnt.Pigment.Quilt
open Quill Orchid Calyx
set_option maxHeartbeats 1000000
variable {xs ys : List Bool} {b c : Bool}

def loop (xs ys : List Bool) := [false,true]++pair xs ys++[true]

theorem closes_loop (h : Fits xs ys) : closes false (loop xs ys)=true := by
  have u := interior 2 (-1) h
  change decide ((exit (1,0) .east (loop xs ys)).1=(0,0) ∧
    (0,0)∉walk (1,0) .east (loop xs ys))=true
  apply decide_eq_true
  have a : exit (1,0) .east [false,true]=((2,-1),.east) := rfl
  have d : walk (1,0) .east [false,true]=[(1,0),(1,-1)] := rfl
  have f : exit (2,-1) .east (pair xs ys)=((0,1),.west) := u.endPose
  rw [loop,List.append_assoc,join,end_append,d,a]
  change (exit (2,-1) .east (pair xs ys++[true])).1=(0,0) ∧
    (0,0)∉[(1,0),(1,-1)]++walk (2,-1) .east (pair xs ys++[true])
  rw [join,end_append,f]
  constructor
  · rfl
  intro t
  rcases List.mem_append.mp t with m|m
  · revert m;decide
  rcases List.mem_append.mp m with m|m
  · have r := u.inside _ m
    unfold Guard at r;omega
  revert m;decide

theorem forbidden (h : Fits xs ys) : ¬Real (pair (true::xs) (false::ys)) := by
  intro z
  have e : Real (([false,true,true,false,true]++(false::(loop xs ys++[false])))++
      [false,true,false,true,true,false]) := by
    simpa only [nest,head,foot,Quill.tile,loop,Bool.not_false,Bool.not_true,
      List.append_assoc,List.nil_append,List.cons_append] using z
  have v := no_circle (split_real (split_real e).1).2
  rw [circle,List.dropLast_concat,closes_loop h] at v
  simp at v

theorem nested_real (h : Real (pair (b::xs) (c::ys))) : Real (pair xs ys) := by
  rw [nest] at h
  exact (split_real (split_real h).2).1

theorem necessary (e : xs.length=ys.length) (h : Real (pair xs ys)) : Fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | contradiction
  | cons b xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      have u := ih (by simpa using e) (nested_real h)
      rw [Fits]
      refine ⟨?_,u⟩
      intro k
      subst b
      cases c
      · exact (forbidden u h).elim
      rfl

theorem containment (e : xs.length=ys.length) : Real (pair xs ys) ↔ Fits xs ys :=
  ⟨necessary e,fun a => legal (interior 0 0 a).simple⟩

theorem value (h : Fits xs ys) :
    Prism.span (pair xs ys)=16*xs.length+12 ∧ Prism.dark (pair xs ys)=8*xs.length+7 := by
  have q := simple (interior 0 0 h).simple
  obtain ⟨a,b⟩ := size (matched h)
  rwa [a,b] at q

#print axioms closes_loop
#print axioms forbidden
#print axioms nested_real
#print axioms containment
#print axioms value
end LangtonsAnt.Pigment.Quilt
