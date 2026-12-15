import QuillTile

/-!
# Nested bit comparisons

One input bit occupies two four-letter tiles, the first a spacer.
The second word is traversed in reverse order, on the return arm.
The intended compatibility test at each address is x → y.
-/
namespace LangtonsAnt.Pigment.Quilt
open Quill
set_option maxHeartbeats 1000000

def head (b : Bool) := tile false ++ tile b
def foot (b : Bool) := tile (!b) ++ tile false

def cap := [true,false,true,false,true,true,false,true,true,false,true,false]

def left : List Bool → List Bool
  | [] => []
  | b::bs => head b ++ left bs

def right : List Bool → List Bool
  | [] => cap
  | b::bs => right bs ++ foot b

def pair (xs ys : List Bool) := left xs ++ right ys

def Fits : List Bool → List Bool → Prop
  | [], [] => True
  | b::xs, c::ys => (b=true → c=true) ∧ Fits xs ys
  | _,_ => False

theorem refl (xs : List Bool) : Fits xs xs := by
  induction xs with
  | nil => trivial
  | cons b xs ih => exact ⟨id,ih⟩

theorem anti {xs ys : List Bool} (a : Fits xs ys) (b : Fits ys xs) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Fits]
  | cons u xs ih =>
    cases ys with
    | nil => contradiction
    | cons v ys =>
      rw [Fits] at a b
      have r := ih a.2 b.2
      have l : u=v := by cases u <;> cases v <;> simp_all
      rw [l,r]

theorem matched {xs ys : List Bool} (h : Fits xs ys) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Fits]
  | cons u xs ih =>
    cases ys with
    | nil => contradiction
    | cons v ys =>
      rw [Fits] at h
      rw [List.length_cons,List.length_cons,ih h.2]

theorem nest (b c : Bool) (xs ys : List Bool) :
    pair (b::xs) (c::ys)=head b++(pair xs ys++foot c) := by
  simp only [pair,left,right,List.append_assoc]

theorem front_size (xs : List Bool) :
    (left xs).length=8*xs.length ∧ (left xs).count true=4*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    rw [left,List.length_append,List.count_append,List.length_cons,ih.1,ih.2,
      show (head b).length=8 by rfl,show (head b).count true=4 by cases b <;> rfl]
    omega

theorem back_size (xs : List Bool) :
    (right xs).length=8*xs.length+12 ∧ (right xs).count true=4*xs.length+7 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    rw [right,List.length_append,List.count_append,List.length_cons,ih.1,ih.2,
      show (foot b).length=8 by rfl,show (foot b).count true=4 by cases b <;> rfl]
    omega

theorem size {xs ys : List Bool} (e : xs.length=ys.length) :
    (pair xs ys).length=16*xs.length+12 ∧ (pair xs ys).count true=8*xs.length+7 := by
  rw [pair,List.length_append,List.count_append,(front_size _).1,(front_size _).2,
    (back_size _).1,(back_size _).2]
  omega

#print axioms refl
#print axioms anti
#print axioms matched
#print axioms nest
#print axioms size
end LangtonsAnt.Pigment.Quilt
