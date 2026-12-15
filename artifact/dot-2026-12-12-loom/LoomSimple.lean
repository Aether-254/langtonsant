import LoomArms

/-!
# Combining two simple paths along their shared middle arm
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt Orchid
set_option maxHeartbeats 1200000
variable {xs ys zs : List Bool}

theorem line (x y : Int) (xs : List Bool) :
    Segment (x,y) .east (left xs) (x+4*xs.length,y) .east
      (Band x (y+1) (4*xs.length)) := by
  induction xs generalizing x with
  | nil => constructor <;> simp [left,walk,exit]
  | cons b xs ih =>
    rw [left,show x+4*(↑(b::xs).length:Int)=x+4+4*xs.length by simp;omega]
    apply (bottom x y b).link (ih (x+4))
    · unfold Base Band;intros;omega
    · unfold Base Band RightZone;intros;simp only [List.length_cons];split at * <;> omega
    unfold Band;intros;simp only [List.length_cons];omega

theorem upper_line (x y : Int) (zs : List Bool) :
    Segment (x,y) .east (high zs) (x+4*zs.length,y) .east
      (fun p => x≤p.1 ∧ p.1<x+4*zs.length ∧ y-1≤p.2 ∧ (p.1=x → y≤p.2)) := by
  induction zs generalizing x with
  | nil => constructor <;> simp [high,walk,exit]
  | cons b zs ih =>
    rw [high,show x+4*(↑(b::zs).length:Int)=x+4+4*zs.length by simp;omega]
    apply (last x y b).link (ih (x+4))
    · unfold Top;intros;omega
    · unfold Top;intros;split at * <;> omega
    intros;omega

theorem leading (xs : List Bool) :
    Segment (0,0) .east (left xs++up) (4*xs.length,2) .west
      (fun p => p.1≤4*xs.length → p.2≤1) := by
  have l := line 0 0 xs
  rw [Int.zero_add] at l
  apply l.link (eastern _ _)
  · unfold Band RightZone;intros;omega
  · unfold Band;intros;omega
  unfold RightZone;intros;omega

theorem trailing (zs : List Bool) :
    Segment (0,2) .west (across++high zs) (4*zs.length,4) .east
      (fun p => p.1≤4*zs.length ∧ 2≤p.2) := by
  have u := upper_line 0 4 zs
  rw [Int.zero_add] at u
  apply (western 0 2).link u
  · unfold LeftZone;intros;omega
  · unfold LeftZone;intros;omega
  intros;omega

theorem fuse {A B C : List Point} (a : (A++B).Nodup) (b : (B++C).Nodup)
    (h : ∀ p∈A, p∉C) : ((A++B)++C).Nodup := by
  obtain ⟨_,v,t⟩ := List.nodup_append.mp b
  apply List.nodup_append.mpr
  refine ⟨a,v,?_⟩
  intro p u q r e
  subst q
  rcases List.mem_append.mp u with g|g
  · exact h p g r
  exact t p g p r rfl

theorem clear (a : Fits xs ys) (b : Fits ys zs) :
    (walk (0,0) .east (triple xs ys zs)).Nodup := by
  have l := leading xs
  have r := trailing zs
  have u := ground 0 0 a
  have v := (roof (4*xs.length) 2 b).simple
  have w := u.simple
  have k : exit (4*xs.length,2) .west (middle ys)=((0,2),.west) := by
    have e := u.endPose
    rw [lowPair,end_append,l.endPose] at e
    exact e
  rw [topPair,join,k] at v
  rw [lowPair,join,l.endPose] at w
  rw [triple,join,u.endPose,lowPair,join,l.endPose]
  apply fuse w v
  intro z g t
  have x := l.inside z g
  have y := r.inside z t
  have e := (matched a).trans (matched b)
  omega

#print axioms leading
#print axioms trailing
#print axioms fuse
#print axioms clear
end LangtonsAnt.Pigment.Loom
