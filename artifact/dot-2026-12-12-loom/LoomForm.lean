import QuiltForm

/-!
# Three parallel arms

The first and last arms encode their arguments west to east. The
middle arm encodes its argument east to west, duplicating each
reply tile. Both turning caps occupy exactly two eight-bit units.
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt
set_option maxHeartbeats 1000000

def reply (b : Bool) := tile (!b) ++ tile (!b)
def crest (b : Bool) := tile true ++ tile b

def up := tile false ++ cap
def across := tile false ++ [false,true,false,true,false,false,true,false,false,true,false,true]

def middle : List Bool → List Bool
  | [] => []
  | b::bs => middle bs ++ reply b

def high : List Bool → List Bool
  | [] => []
  | b::bs => crest b ++ high bs

def lowPair (xs ys : List Bool) := (left xs++up)++middle ys
def topPair (ys zs : List Bool) := middle ys++(across++high zs)
def triple (xs ys zs : List Bool) := lowPair xs ys++(across++high zs)

theorem low_nest (x y : Bool) (xs ys : List Bool) :
    lowPair (x::xs) (y::ys)=head x++(lowPair xs ys++reply y) := by
  simp only [lowPair,left,middle,List.append_assoc]

theorem top_nest (y z : Bool) (ys zs : List Bool) :
    topPair (ys++[y]) (zs++[z])=reply y++(topPair ys zs++crest z) := by
  have m (l : List Bool) : middle (l++[y])=reply y++middle l := by
    induction l with
    | nil => simp [middle]
    | cons b l ih => rw [List.cons_append,middle,ih,middle,List.append_assoc]
  have h (l : List Bool) : high (l++[z])=high l++crest z := by
    induction l with
    | nil => simp [high]
    | cons b l ih => rw [List.cons_append,high,ih,high,List.append_assoc]
  simp only [topPair,m,h,List.append_assoc]

theorem middle_reverse (xs : List Bool) :
    middle xs = xs.reverse.flatMap reply := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [middle,ih]

theorem middle_size (xs : List Bool) :
    (middle xs).length=8*xs.length ∧ (middle xs).count true=4*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    rw [middle,List.length_append,List.count_append,List.length_cons,ih.1,ih.2,
      show (reply b).length=8 by rfl,show (reply b).count true=4 by cases b <;> rfl]
    omega

theorem high_size (xs : List Bool) :
    (high xs).length=8*xs.length ∧ (high xs).count true=4*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    rw [high,List.length_append,List.count_append,List.length_cons,ih.1,ih.2,
      show (crest b).length=8 by rfl,show (crest b).count true=4 by cases b <;> rfl]
    omega

theorem full_size {xs ys zs : List Bool} (a : xs.length=ys.length)
    (b : ys.length=zs.length) :
    (triple xs ys zs).length=24*xs.length+32 ∧
    (triple xs ys zs).count true=12*xs.length+16 := by
  simp only [triple,lowPair,List.length_append,List.count_append,
    (front_size _).1,(front_size _).2,(middle_size _).1,(middle_size _).2,
    (high_size _).1,(high_size _).2,show up.length=16 by rfl,
    show across.length=16 by rfl,show up.count true=9 by rfl,
    show across.count true=7 by rfl]
  omega

#print axioms low_nest
#print axioms top_nest
#print axioms middle_reverse
#print axioms full_size
end LangtonsAnt.Pigment.Loom
