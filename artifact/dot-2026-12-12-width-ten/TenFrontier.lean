import TenMask

/-!
Exact executable replay of *one* launch through a blank or previously visited
east half-strip.  No vertical or horizontal truncation of the tape: bits beyond
the binary expansion are white.  Reaching a wall, returning west and meeting
the canonical seed are disjoint first-stop outcomes.  Exhaustion is not success.
-/
namespace LangtonsAnt.WidthTen

theorem CellMask.unique {X B : Int} {a : Board} {m n : Nat}
    (hm : CellMask X B a m) (hn : CellMask X B a n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  let p : Point := (X+(j/11:Nat), B+(j%11:Nat)-(X+(j/11:Nat)))
  have hx : X ≤ p.1 := by dsimp [p]; omega
  have hl : B ≤ weight p := by dsimp [weight,p]; omega
  have hu : weight p ≤ B+10 := by dsimp [weight,p]; omega
  have he := (hm p hx hl hu).symm.trans (hn p hx hl hu)
  have : 11*(p.1-X).toNat + (weight p-B).toNat = j := by
    dsimp [weight,p]
    omega
  rwa [this] at he

def seedBits : Nat := 0x300780b41bc2a865a

inductive Outcome where
  | wall
  | west (mask : Nat) (height : Int)
  | seed
  | timeout
  deriving Repr, DecidableEq

def dx : Direction → Int
  | .north | .south => 0
  | .east => 1
  | .west => -1

def dy : Direction → Int
  | .north | .east => 1
  | .south | .west => -1

def go : Nat → Nat → Int → Int → Direction → Outcome
  | 0, _, _, _, _ => .timeout
  | f+1, b, x, y, d =>
    if y < 0 ∨ 10 < y then .wall
    else if x < 0 then .west b y
    else if y = 2 ∧ d = .east ∧ b >>> (11*x.toNat) = seedBits then .seed
    else
      let j := 11*x.toNat + y.toNat
      let e := turn (b.testBit j) d
      go f (b ^^^ 2^j) (x + dx e) (y + dy e) e

def AtSeed (B : Int) (s : State) : Prop :=
  weight s.pos = B+2 ∧ s.dir = .east ∧ CellMask s.pos.1 B s.board seedBits

/-- Reference semantics on the *actual* infinite board, stopping at the first
violation, west exit or exact seed. Uses no compressed transition function. -/
def Physical (X B : Int) : Nat → State → Outcome → Prop
  | 0, _, r => Outcome.timeout = r
  | f+1, s, r =>
    if weight s.pos < B ∨ B+10 < weight s.pos then Outcome.wall = r
    else if s.pos.1 < X then ∃ m, CellMask X B s.board m ∧ Outcome.west m (weight s.pos-B) = r
    else (AtSeed B s ∧ Outcome.seed = r) ∨ (¬ AtSeed B s ∧ Physical X B f (step s) r)

private theorem move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move,dx] <;> omega

private theorem move_y (p : Point) (d : Direction) :
    weight (move p d) = weight p + dy d := by
  cases d <;> simp [move,dy,weight] <;> omega

theorem seed_iff {X B : Int} {s : State} {b : Nat}
    (hb : CellMask X B s.board b) (hx : X ≤ s.pos.1) :
    (weight s.pos-B = 2 ∧ s.dir = .east ∧ b >>> (11*(s.pos.1-X).toNat) = seedBits)
      ↔ AtSeed B s := by
  constructor
  · rintro ⟨h,d,e⟩
    exact ⟨by omega,d,by rw [← e]; exact hb.shift hx⟩
  · rintro ⟨h,d,m⟩
    exact ⟨by omega,d,(hb.shift hx).unique m⟩

/-- Both soundness and completeness, for every represented board, fuel and
outcome. In particular a time-out is never identified with a wall crossing. -/
theorem go_exact {X B : Int} {s : State} {b : Nat}
    (hb : CellMask X B s.board b) (f : Nat) (r : Outcome) :
    go f b (s.pos.1-X) (weight s.pos-B) s.dir = r ↔ Physical X B f s r := by
  induction f generalizing b s with
  | zero => rfl
  | succ f ih =>
    rw [go, Physical]
    by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
    · rw [ite_eq_left hw,ite_eq_left (by omega : weight s.pos-B < 0 ∨ 10 < weight s.pos-B)]
    rw [ite_eq_right hw, ite_eq_right (by omega : ¬ (weight s.pos-B < 0 ∨ 10 < weight s.pos-B))]
    by_cases hx : s.pos.1 < X
    · rw [ite_eq_left hx,ite_eq_left (by omega : s.pos.1-X < 0)]
      exact ⟨fun he => ⟨b,hb,he⟩,fun ⟨m,hm,he⟩ => by rw [hb.unique hm]; exact he⟩
    rw [ite_eq_right hx, ite_eq_right (by omega : ¬ (s.pos.1-X < 0))]
    have hxs : X ≤ s.pos.1 := by omega
    by_cases hs : AtSeed B s
    · rw [ite_eq_left ((seed_iff hb hxs).mpr hs)]
      simp [hs]
    rw [ite_eq_right (mt (seed_iff hb hxs).mp hs)]
    simp only [hs, false_and, not_false_eq_true, true_and, false_or]
    have hl : B ≤ weight s.pos := by omega
    have hu : weight s.pos ≤ B+10 := by omega
    have hnext := ih (s := step s) (hb.flip_at hxs hl hu)
    simp only [step,move_x,move_y,hb _ hxs hl hu] at hnext
    rw [show ∀ a b c : Int, a+b-c=a-c+b by intros; omega] at hnext
    rw [show ∀ a b c : Int, a+b-c=a-c+b by intros; omega] at hnext
    simpa only [step, hb _ hxs hl hu] using hnext

#print axioms go_exact
end LangtonsAnt.WidthTen
