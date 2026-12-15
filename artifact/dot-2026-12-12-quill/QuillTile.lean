import OrchidBare

/-!
# A row of writable bits

Each four-read tile advances two columns to the east. Its second
query is just above (true) or below (false) the starting point.
The final arrival of a script is not yet a queried point.
-/
namespace LangtonsAnt.Pigment.Quill
open Orchid
set_option maxHeartbeats 1000000
variable {xs ys : List Bool} {p q r : Point} {d e f : Direction}
  {A B C : Point → Prop}

structure Segment (p : Point) (d : Direction) (xs : List Bool)
    (q : Point) (e : Direction) (A : Point → Prop) : Prop where
  simple : (walk p d xs).Nodup
  endPose : exit p d xs=(q,e)
  inside : ∀ z∈walk p d xs, A z

theorem end_append (p : Point) (d : Direction) (xs ys : List Bool) :
    exit p d (xs++ys)=exit (exit p d xs).1 (exit p d xs).2 ys := by
  induction xs generalizing p d with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append,exit,ih]

theorem Segment.link (u : Segment p d xs q e A) (v : Segment q e ys r f B)
    (sep : ∀ z, A z → B z → False) (left : ∀ z, A z → C z)
    (right : ∀ z, B z → C z) : Segment p d (xs++ys) r f C := by
  constructor
  · rw [join,u.endPose]
    refine List.nodup_append.mpr ⟨u.simple,v.simple,?_⟩
    intro z a w b c
    subst w
    exact sep z (u.inside z a) (v.inside z b)
  · rw [end_append,u.endPose]
    exact v.endPose
  rw [join,u.endPose]
  intro z h
  rcases List.mem_append.mp h with a|a
  · exact left z (u.inside _ a)
  exact right z (v.inside _ a)

theorem Segment.last (u : Segment p d xs q e A) (h : ¬ A q) (b : Bool) :
    (walk p d (xs++[b])).Nodup := by
  rw [join,u.endPose]
  refine List.nodup_append.mpr ⟨u.simple,by simp [walk],?_⟩
  intro z a w g c
  have l : w=q := List.mem_singleton.mp g
  exact h (l ▸ c ▸ u.inside z a)

def tile (b : Bool) := [b,!b,!b,b]

def write : List Bool → List Bool
  | [] => []
  | b::bs => tile b ++ write bs

theorem write_len (xs : List Bool) : (write xs).length=4*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [write,List.length_append,ih,List.length_cons,show (tile b).length=4 by rfl]
    omega

theorem write_join (xs ys : List Bool) : write (xs++ys)=write xs++write ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.cons_append,write,ih,write,List.append_assoc]

def Band (x y w : Int) (z : Point) := x≤z.1 ∧ z.1<x+w ∧ z.2≤y

theorem single (x y : Int) (b : Bool) :
    Segment (x,y) .east (tile b) (x+2,y) .east
      (Band x (if b then y+1 else y) 2) := by
  cases b <;> constructor <;>
    simp [tile,walk,exit,turn,move,Direction.right,Direction.left,Band] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem row (x y : Int) (xs : List Bool) :
    Segment (x,y) .east (write xs) (x+2*xs.length,y) .east
      (Band x (y+1) (2*xs.length)) := by
  induction xs generalizing x with
  | nil => constructor <;> simp [write,walk,exit]
  | cons b xs ih =>
    rw [write,show x+2*(↑(b::xs).length:Int)=x+2+2*xs.length by simp;omega]
    apply (single x y b).link (ih (x+2))
    · unfold Band;intros;omega
    · unfold Band;intros;split at * <;> simp only [List.length_cons] <;> omega
    unfold Band;intros;simp only [List.length_cons];omega

#print axioms Segment.link
#print axioms Segment.last
#print axioms write_len
#print axioms single
#print axioms row
end LangtonsAnt.Pigment.Quill
