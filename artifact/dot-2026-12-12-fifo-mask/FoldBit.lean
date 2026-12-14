import FoldScale

/-!
# A kernel-reducible board for unrestricted integer coordinates

A nonnegative square shell of index s has s+1 used offsets, all
strictly below the next square. Pair the two zigzagged coordinates
on such shells. This is an injection on the *whole* lattice, so the
mask simulation has no clipping or out-of-range convention.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def zig : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def shell (x y : Nat) := (x+y)*(x+y)+x

def index (p : Point) := shell (zig p.1) (zig p.2)

theorem zig_injective {i j : Int} (h : zig i=zig j) : i=j := by
  cases i <;> cases j <;> simp only [zig] at h <;> first | (congr 1 <;> omega) | omega

private theorem shell_lt {x y a b : Nat} (h : x+y<a+b) :
    shell x y<shell a b := by
  have hh := Nat.mul_le_mul (show x+y+1≤a+b by omega) (show x+y+1≤a+b by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (x+y) (x+y) 1,Nat.mul_one] at hh
  unfold shell
  omega

theorem shell_injective {x y a b : Nat} (h : shell x y=shell a b) : x=a ∧ y=b := by
  have he : x+y=a+b := by
    rcases Nat.lt_trichotomy (x+y) (a+b) with hl|he|hr
    · exact (Nat.ne_of_lt (shell_lt hl) h).elim
    · exact he
    exact (Nat.ne_of_lt (shell_lt hr) h.symm).elim
  unfold shell at h
  rw [he] at h
  omega

theorem index_injective {p q : Point} (h : index p=index q) : p=q := by
  have hx := shell_injective h
  exact Prod.ext (zig_injective hx.1) (zig_injective hx.2)

def board (b : Nat) : Board := fun p => b.testBit (index p)

def paint (b : Nat) (p : Point) := b ^^^ (2^index p)

theorem board_zero : board 0=(fun _ => false) := by
  funext p
  simp [board]

theorem board_paint (b : Nat) (p : Point) :
    board (paint b p)=flip (board b) p := by
  funext q
  rw [board,paint,Nat.testBit_xor,Nat.testBit_two_pow,flip]
  by_cases h : q=p
  · subst q
    simp [board]
  have he : index p≠index q := fun hh => h (index_injective hh).symm
  simp [board,h,he]

structure Ant where
  mask : Nat
  pos : Point
  dir : Direction

def unpack (c : Ant) : State := ⟨board c.mask,c.pos,c.dir⟩

def tick (c : Ant) : Ant :=
  let d := turn (c.mask.testBit (index c.pos)) c.dir
  ⟨paint c.mask c.pos,move c.pos d,d⟩

theorem unpack_tick (c : Ant) : unpack (tick c)=step (unpack c) := by
  simp only [unpack,tick,step,board_paint]
  rfl

#print axioms index_injective
#print axioms board_paint
#print axioms unpack_tick

end LangtonsAnt.FreshPieces.Fold.Code
