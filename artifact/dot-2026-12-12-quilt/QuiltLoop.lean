import QuiltForm
import QuillShelf

/-!
# The disjoint two-arm geometry
-/
namespace LangtonsAnt.Pigment.Quilt
open Quill Orchid
set_option maxHeartbeats 2000000

def Guard (x y : Int) (p : Point) :=
  x-1≤p.1 ∧ (p.1=x-1 → y+2≤p.2)

def Floor (x y : Int) (b : Bool) (p : Point) :=
  Band x (if b then y+1 else y) 4 p

def Roof (x y : Int) (b : Bool) (p : Point) :=
  Guard x y p ∧ p.1≤x+2 ∧ (if b then y+2 else y+1)≤p.2

theorem out (x y : Int) (b : Bool) :
    Segment (x,y) .east (head b) (x+4,y) .east (Floor x y b) := by
  have t := single (x+2) y b
  rw [show x+2+2=x+4 by omega] at t
  apply (single x y false).link t
  · unfold Band;intros;omega
  · cases b <;> simp [Floor,Band] <;> intros <;> omega
  unfold Floor Band;intros;omega

theorem home (x y : Int) (b : Bool) :
    Segment (x+2,y+2) .west (foot b) (x-2,y+2) .west (Roof x y b) := by
  cases b <;> constructor <;>
    simp [foot,tile,walk,exit,turn,move,Direction.right,Direction.left,Roof,Guard] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem around (x y : Int) :
    Segment (x,y) .east cap (x-2,y+2) .west (Guard x y) := by
  have a : Segment (x,y+4) .west [true,false,true,false] (x-2,y+2) .west
      (fun p => Guard x y p ∧ p.1≤x ∧ y+2≤p.2) := by
    constructor <;>
      simp [walk,exit,turn,move,Direction.right,Direction.left,Guard] <;>
      (repeat' first | apply And.intro | (intro) | omega)
  apply (climb x y).link a
  · unfold East;intros;omega
  · unfold East Guard;intros;omega
  exact fun _ h => h.1

theorem interior (x y : Int) {xs ys : List Bool} (h : Fits xs ys) :
    Segment (x,y) .east (pair xs ys) (x-2,y+2) .west (Guard x y) := by
  induction xs generalizing x ys with
  | nil =>
    cases ys with
    | nil => exact around x y
    | cons => contradiction
  | cons b xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      rw [Fits] at h
      have t := ih (x+4) h.2
      rw [show x+4-2=x+2 by omega] at t
      have u : Segment (x+4,y) .east (pair xs ys++foot c) (x-2,y+2) .west
          (fun z => Guard (x+4) y z ∨ Roof x y c z) := by
        apply t.link (home x y c)
        · unfold Roof Guard;intros;omega
        · exact fun _ a => .inl a
        exact fun _ a => .inr a
      rw [nest]
      apply (out x y b).link u
      · intro z a v
        unfold Floor Band at a
        rcases v with v|v
        · unfold Guard at v
          split at a <;> omega
        unfold Roof at v
        have j := h.1
        cases b <;> cases c <;> simp at a v j <;> omega
      · unfold Floor Band Guard;intros;omega
      intro z v
      rcases v with v|v
      · unfold Guard at *;omega
      exact v.1

#print axioms out
#print axioms home
#print axioms around
#print axioms interior
end LangtonsAnt.Pigment.Quilt
