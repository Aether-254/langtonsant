import LoomForm
import QuiltLoop

/-!
# The two turning caps and the matched eight-bit pieces
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt Orchid
set_option maxHeartbeats 2500000

def RightZone (x y : Int) (p : Point) := x≤p.1 ∧ (p.1=x → p.2≤y)
def LeftZone (x y : Int) (p : Point) := p.1≤x ∧ (p.1=x → p.2≤y+1)
def Base (x y : Int) (b : Bool) (p : Point) :=
  RightZone x y p ∧ p.1<x+4 ∧ p.2≤(if b then y+1 else y)
def Middle (x y : Int) (b : Bool) (p : Point) :=
  x-4<p.1 ∧ p.1≤x ∧ (if b then y else y-1)≤p.2 ∧ p.2≤(if b then y+1 else y)
def Top (x y : Int) (b : Bool) (p : Point) :=
  x≤p.1 ∧ p.1<x+4 ∧ (if b then y else y-1)≤p.2 ∧ (p.1=x → y≤p.2)

theorem eastern (x y : Int) :
    Segment (x,y) .east up (x,y+2) .west (RightZone x y) := by
  have h := around (x+2) y
  rw [show x+2-2=x by omega] at h
  apply (single x y false).link h
  · simp only [Guard,Band,Bool.false_eq_true,ite_false];intros;omega
  · simp only [Band,RightZone,Bool.false_eq_true,ite_false];intros;omega
  unfold Guard RightZone;intros;omega

theorem western (x y : Int) :
    Segment (x,y) .west across (x,y+2) .east
      (fun p => LeftZone x y p ∧ y≤p.2) := by
  constructor <;>
    simp [across,tile,walk,exit,turn,move,Direction.right,Direction.left,LeftZone] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem bottom (x y : Int) (b : Bool) :
    Segment (x,y) .east (head b) (x+4,y) .east (Base x y b) := by
  cases b <;> constructor <;>
    simp [head,tile,walk,exit,turn,move,Direction.right,Direction.left,Base,RightZone] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem inverse (x y : Int) (b : Bool) :
    Segment (x,y) .west (reply b) (x-4,y) .west (Middle x y b) := by
  cases b <;> constructor <;>
    simp [reply,tile,walk,exit,turn,move,Direction.right,Direction.left,Middle] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem last (x y : Int) (b : Bool) :
    Segment (x,y) .east (crest b) (x+4,y) .east (Top x y b) := by
  cases b <;> constructor <;>
    simp [crest,tile,walk,exit,turn,move,Direction.right,Direction.left,Top] <;>
    (repeat' first | apply And.intro | (intro) | omega)

#print axioms eastern
#print axioms western
#print axioms bottom
#print axioms inverse
#print axioms last
end LangtonsAnt.Pigment.Loom
