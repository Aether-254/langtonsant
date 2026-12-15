import LoomArms
import CalyxAbide

/-!
# Both mismatches force an equal-bit return
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt Orchid Calyx
set_option maxHeartbeats 1500000
variable {xs ys zs : List Bool}

def bottomLoop (xs ys : List Bool) :=
  [false,true] ++ lowPair xs ys ++ [true,false,false,true,true]

def topLoop (ys zs : List Bool) :=
  [true,false] ++ topPair ys zs ++ [true,false,false,true,false]

theorem low_return (h : Fits xs ys) : closes false (bottomLoop xs ys)=true := by
  have u := ground 2 (-1) h
  change decide ((exit (1,0) .east (bottomLoop xs ys)).1=(0,0) ∧
    (0,0)∉walk (1,0) .east (bottomLoop xs ys))=true
  apply decide_eq_true
  have a : exit (1,0) .east [false,true]=((2,-1),.east) := rfl
  have d : walk (1,0) .east [false,true]=[(1,0),(1,-1)] := rfl
  have f : exit (2,-1) .east (lowPair xs ys)=((2,1),.west) := u.endPose
  rw [bottomLoop,List.append_assoc,join,end_append,d,a]
  change (exit (2,-1) .east (lowPair xs ys++[true,false,false,true,true])).1=(0,0) ∧
    (0,0)∉[(1,0),(1,-1)]++walk (2,-1) .east (lowPair xs ys++[true,false,false,true,true])
  rw [join,end_append,f]
  constructor
  · rfl
  intro t
  rcases List.mem_append.mp t with m|m
  · revert m;decide
  rcases List.mem_append.mp m with m|m
  · have r := u.inside _ m
    unfold RightZone at r;omega
  revert m;decide

theorem high_return (h : Fits ys zs) : closes true (topLoop ys zs)=true := by
  have u := roof (-2) (-1) h
  change decide ((exit (-1,0) .west (topLoop ys zs)).1=(0,0) ∧
    (0,0)∉walk (-1,0) .west (topLoop ys zs))=true
  apply decide_eq_true
  have a : exit (-1,0) .west [true,false]=((-2,-1),.west) := rfl
  have d : walk (-1,0) .west [true,false]=[(-1,0),(-1,-1)] := rfl
  have f : exit (-2,-1) .west (topPair ys zs)=((-2,1),.east) := u.endPose
  rw [topLoop,List.append_assoc,join,end_append,d,a]
  change (exit (-2,-1) .west (topPair ys zs++[true,false,false,true,false])).1=(0,0) ∧
    (0,0)∉[(-1,0),(-1,-1)]++walk (-2,-1) .west (topPair ys zs++[true,false,false,true,false])
  rw [join,end_append,f]
  constructor
  · rfl
  intro t
  rcases List.mem_append.mp t with m|m
  · revert m;decide
  rcases List.mem_append.mp m with m|m
  · have r := u.inside _ m
    unfold LeftZone at r;omega
  revert m;decide

#print axioms low_return
#print axioms high_return
end LangtonsAnt.Pigment.Loom
