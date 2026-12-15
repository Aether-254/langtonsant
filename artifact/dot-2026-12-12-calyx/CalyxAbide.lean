import OrchidBare

/-!
# Local return tests on read words

The endpoints of a first return to the starting site must differ.
`circle` recognizes a contradiction: the proposed first and last
bits coincide and there is no intervening visit to that site. We
normalize the initial pose to the origin facing north.
-/
namespace LangtonsAnt.Pigment.Calyx
open Orchid
set_option maxHeartbeats 1000000
variable {xs ys zs : List Bool}

def closes (x : Bool) (ys : List Bool) : Bool :=
  let d := turn x .north
  let p := move (0,0) d
  decide ((exit p d ys).1=(0,0) ∧ (0,0)∉walk p d ys)

def circle : List Bool → Bool
  | [] => false
  | x::ys => ys.getLast? == some x && closes x ys.dropLast

/-- Here the middle word can be any length; the final monitor uses
only the five- and nine-letter cases. -/
def Sound (xs : List Bool) := ∀ a b c, xs=a++b++c → circle b=false

theorem sound_suffix (h : Sound xs) (r : ys.IsSuffix xs) : Sound ys := by
  obtain ⟨u,rfl⟩ := r
  rintro a b c rfl
  exact h (u++a) b c (by simp [List.append_assoc])

theorem sound_prefix (h : Sound xs) (r : ys.IsPrefix xs) : Sound ys := by
  obtain ⟨u,rfl⟩ := r
  rintro a b c rfl
  exact h a b (c++u) (by simp [List.append_assoc])

theorem sound_drop (h : Sound xs) (n : Nat) : circle (xs.drop n)=false :=
  h (xs.take n) (xs.drop n) [] (by simp)

def badEnd (xs : List Bool) :=
  circle (xs.drop (xs.length-5)) || circle (xs.drop (xs.length-9))

theorem sound_fail (h : Sound xs) : badEnd xs=false := by
  rw [badEnd,sound_drop h,sound_drop h];rfl

#print axioms sound_suffix
#print axioms sound_prefix
#print axioms sound_fail
end LangtonsAnt.Pigment.Calyx
