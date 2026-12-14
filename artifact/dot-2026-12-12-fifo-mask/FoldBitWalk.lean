import FoldBit

/-!
# Bit-backed FIFO controller

The carrier is the only change to the finite test. Each step still
computes the physical turn and toggles exactly one integer-lattice
site. Pending tickets and column tests are unchanged.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def start (b : Nat) (y : Int) : Ant := ⟨b,(0,y),.east⟩

def walk (v : Point) : Nat → Ant → Int → List Ticket → List Int → Bool
  | 0,_,_,_,_ => false
  | n+1,c,o,q,l =>
    let z := tick (tick c)
    if z.pos.1<0 then
      match l with
      | [] => false
      | y::ys => walk v n (start z.mask y) y (q++[(o,z.pos.2)]) ys
    else if z.pos.1<v.1 then walk v n z o q l
    else match q with
    | [] => decide (z.pos.2=o+v.2 ∧ n=0 ∧ l=[])
    | (u,r)::qs => decide (z.pos.2=u+v.2) &&
        walk v n ⟨z.mask,(v.1-1,r+v.2),.west⟩ o qs l

def check (v : Point) (P : Nat) (l : List Int) :=
  decide (0<v.1 ∧ P%2=0) && walk v (P/2) (start 0 0) 0 [] l

theorem walk_eq (v : Point) (n : Nat) (c : Ant) (o : Int) (q : List Ticket)
    (l : List Int) : walk v n c o q l=walker v n (unpack c) o q l := by
  induction n generalizing c o q l with
  | zero => rfl
  | succ n ih =>
    rw [walk.eq_def,walker.eq_def]
    dsimp only
    rw [←unpack_tick,←unpack_tick]
    generalize tick (tick c)=z
    by_cases hx : z.pos.1<0
    · simp only [unpack,hx,ite_true]
      cases l with
      | nil => rfl
      | cons y ys => exact ih (start z.mask y) y _ ys
    by_cases he : z.pos.1<v.1
    · simp only [unpack,hx,ite_false,he,ite_true]
      exact ih z o q l
    simp only [unpack,hx,he,ite_false]
    cases q with
    | nil => rfl
    | cons yz qs =>
      obtain ⟨y,r⟩ := yz
      simp only [ih,unpack]
      rfl

theorem check_eq (v : Point) (P : Nat) (l : List Int) :
    check v P l=test v P l := by
  rw [check,test,walk_eq]
  simp only [unpack,start,board_zero]

#print axioms walk_eq
#print axioms check_eq

end LangtonsAnt.FreshPieces.Fold.Code
