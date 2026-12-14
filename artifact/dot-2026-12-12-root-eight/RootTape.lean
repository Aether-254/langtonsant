import RootPartial

/-!
# A finite online tape on the whole integer lattice

Zig-zag coordinates and square pairing avoid all radius assumptions.
The two masks record the known sites and their black bits. There is no
bounded-box aliasing, and dropping unknown bits is never required.
-/

namespace LangtonsAnt.RangePower.Root

structure Tape where
  x : Nat
  y : Nat
  d : Direction
  known : Nat
  black : Nat

namespace Tape

def code (z : Int) := 2*z.natAbs - if z < 0 then 1 else 0

def pair (x y : Nat) := (x+y)*(x+y) + x

def key (p : Point) := pair (code p.1) (code p.2)

def inc (z : Nat) := if z%2=0 then z+2 else z-2

def dec (z : Nat) := if z=0 then 1 else if z%2=0 then z-2 else z+2

def rad (z : Nat) := z + z%2

private theorem pair_lt {x y u v : Nat} (h : x+y < u+v) : pair x y < pair u v := by
  have he := Nat.mul_le_mul (show x+y+1 ≤ u+v from h) (show x+y+1 ≤ u+v from h)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at he
  unfold pair
  omega

theorem key_injective {p q : Point} (h : key p=key q) : p=q := by
  have he : code p.1+code p.2=code q.1+code q.2 := by
    rcases Nat.lt_trichotomy (code p.1+code p.2) (code q.1+code q.2) with hu|hu|hu
    · exact False.elim ((Nat.ne_of_lt (pair_lt hu)) h)
    · exact hu
    · exact False.elim ((Nat.ne_of_lt (pair_lt hu)) h.symm)
  unfold key pair at h
  rw [he] at h
  have h₁ : code p.1=code q.1 := by omega
  have h₂ : code p.2=code q.2 := by omega
  have hu : ∀ x y, code x=code y → x=y := by
    intro x y
    unfold code
    split <;> split <;> omega
  exact Prod.ext (hu _ _ h₁) (hu _ _ h₂)

theorem inc_code (z : Int) : inc (code z) = code (z+1) := by
  unfold inc code
  split <;> split <;> split <;> omega

theorem dec_code (z : Int) : dec (code z) = code (z-1) := by
  unfold dec code
  repeat' first | omega | split

theorem rad_code (z : Int) : rad (code z) = 2*z.natAbs := by
  unfold rad code
  split <;> omega

def stepX (x : Nat) : Direction → Nat
  | .east => inc x
  | .west => dec x
  | _ => x

def stepY (y : Nat) : Direction → Nat
  | .north => inc y
  | .south => dec y
  | _ => y

def Good (t : Tape) (s : State) : Prop :=
  t.x=code s.pos.1 ∧ t.y=code s.pos.2 ∧ t.d=s.dir ∧
    ∀ p, t.known.testBit (key p)=true → t.black.testBit (key p)=s.board p

def advance (t : Tape) (b : Bool) : Tape :=
  let d := turn b t.d
  let m := 1 <<< pair t.x t.y
  let z := t.black ||| m
  ⟨stepX t.x d,stepY t.y d,d,t.known ||| m,if b then z ^^^ m else z⟩

def check (t : Tape) (f : Bool → Bool) : Bool :=
  let i := pair t.x t.y
  if t.known.testBit i then f (t.black.testBit i) else f false && f true

def hit (t : Tape) := if t.x+t.y=0 then 1 else 0

def delay (t : Tape) : Nat :=
  max (rad t.x - if t.d.horizontal then 0 else 1)
      (rad t.y - if t.d.horizontal then 1 else 0)

def fresh : Tape := ⟨0,0,.north,0,0⟩

variable {t : Tape} {s : State}

theorem Good.hit (h : t.Good s) : t.hit = tick s.pos := by
  unfold Tape.hit tick
  rw [h.1,h.2.1]
  have he : code s.pos.1 + code s.pos.2 = 0 ↔ s.pos=O := by
    simp only [code,O,Prod.ext_iff]
    split <;> split <;> omega
  simp only [he]

theorem Good.delay (h : t.Good s) : t.delay = dist s.pos s.dir := by
  simp only [Tape.delay,dist,h.1,h.2.1,h.2.2.1,rad_code]

theorem Good.check (h : t.Good s) {f : Bool → Bool} (hc : t.check f=true) :
    f (s.board s.pos)=true := by
  simp only [Tape.check,h.1,h.2.1] at hc
  split at hc
  next he => rwa [←h.2.2.2 _ he]
  next =>
    rw [Bool.and_eq_true] at hc
    cases s.board s.pos
    · exact hc.1
    · exact hc.2

private theorem bit (p q : Point) :
    (1 <<< key p).testBit (key q) = decide (p=q) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  by_cases he : p=q
  · simp [he]
  · simp [he,show key p≠key q from fun h => he (key_injective h)]

theorem Good.advance (h : t.Good s) :
    (t.advance (s.board s.pos)).Good (step s) := by
  obtain ⟨hx,hy,hd,hk⟩ := h
  simp only [Good,Tape.advance,step,hx,hy,hd]
  refine ⟨?_,?_,trivial,?_⟩
  · cases turn (s.board s.pos) s.dir <;> simp [stepX,move,inc_code,dec_code]
  · cases turn (s.board s.pos) s.dir <;> simp [stepY,move,inc_code,dec_code]
  · intro p
    change (t.known ||| 1 <<< key s.pos).testBit (key p)=true →
      (if s.board s.pos then (t.black ||| 1 <<< key s.pos) ^^^ (1 <<< key s.pos)
      else t.black ||| 1 <<< key s.pos).testBit (key p)=flip s.board s.pos p
    by_cases he : p=s.pos
    · subst p
      cases hb : s.board s.pos <;> simp [hb,Nat.testBit_or,Nat.testBit_xor]
    · cases hb : s.board s.pos <;>
        simp [-Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_xor,bit,Ne.symm he,he] <;> exact hk p

end Tape
end LangtonsAnt.RangePower.Root
