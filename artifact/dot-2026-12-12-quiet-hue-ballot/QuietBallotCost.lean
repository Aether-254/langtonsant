import QuietBallotSlots

/-!
# Alphabet size from nonnegative unit-step walks

For each hue count possible ordered signs for its clock slots,
discarding walks which cross below zero. Their product is the
number of codes in the abstract four-counter model. Geometry
and color consistency of an actual ant are not imposed here.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open RangePower.Root.Phase (Hue)
open HueDecode (Clock Counts channel)

def ways (x y : Nat) : Nat → Nat
  | 0 => if x=y then 1 else 0
  | n+1 => ways (x+1) y n+(if x=0 then 0 else ways (x-1) y n)

def product (f : Counts) := f (false,false)*f (false,true)*f (true,false)*f (true,true)

def put (A : Counts) (C : Hue) (x : Nat) : Counts :=
  fun D => if C=D then x else A D

def up (A : Counts) (C : Hue) := put A C (A C+1)
def down (A : Counts) (C : Hue) := put A C (A C-1)

def weights (o : Clock) (A B : Counts) (a n : Nat) : Counts :=
  fun C => ways (A C) (B C) (slots o a n C)

def budget (o : Clock) (A B : Counts) (a n : Nat) :=
  product (weights o A B a n)

def splitAt (o : Clock) (A B : Counts) (a n : Nat) :=
  budget o (up A (channel o a)) B (a+1) n

theorem product_zero (A : Counts) (C : Hue) : product (put A C 0)=0 := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> simp [product,put]

theorem product_add (A : Counts) (C : Hue) (p q : Nat) :
    product (put A C (p+q))=product (put A C p)+product (put A C q) := by
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> simp [product,put,Nat.mul_add,Nat.add_mul]

theorem cost_zero (o : Clock) (A : Counts) (a : Nat) : budget o A A a 0=1 := by
  simp [budget,product,weights,slots,ways]

theorem target {o : Clock} {A B : Counts} {a : Nat}
    (h : 0<budget o A B a 0) : A=B := by
  funext C
  by_cases he : A C=B C
  · exact he
  have hx : weights o A B a 0=put (weights o A B a 0) C 0 := by
    funext D
    by_cases hd : C=D
    · subst D
      simp [put,weights,slots,ways,he]
    simp [put,hd]
  rw [budget,hx,product_zero] at h
  omega

theorem weight_put (o : Clock) (A B : Counts) (a n : Nat) (C : Hue) (x : Nat) :
    weights o (put A C x) B a n=
      put (weights o A B a n) C (ways x (B C) (slots o a n C)) := by
  funext D
  by_cases he : C=D
  · subst D
    simp [put,weights]
  simp [put,weights,he]

theorem weight_step (o : Clock) (A B : Counts) (a n : Nat) :
    let C := channel o a
    weights o A B a (n+1)=put (weights o A B (a+1) n) C
      (ways (A C) (B C) (slots o (a+1) n C+1)) := by
  dsimp only
  funext D
  by_cases he : channel o a=D
  · subst D
    simp [put,weights,prepend]
  simp [put,weights,prepend,he]

theorem bill (o : Clock) (A B : Counts) (a n : Nat) :
    budget o A B a (n+1)=splitAt o A B a n+
      (if A (channel o a)=0 then 0 else budget o (down A (channel o a)) B (a+1) n) := by
  unfold splitAt budget up down
  rw [weight_step,ways,product_add,weight_put,weight_put]
  split <;> simp only [product_zero]

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
