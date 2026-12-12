import BarrierTree

/-!
A nine-cell memory plus its untouched rim. The three column bases
form a staircase. Four input ports, 150 reachable masks, at most 20
steps per local trajectory. The flag records a visit to the highest
admissible point in the third column. Once set, it may not be cleared:
such a trajectory must cross the roof before leaving the local region.
-/
namespace LangtonsAnt.Oblique.Crown
open WhiteBarrier

def focus (x h : Int) : Prop := 0 ≤ x ∧ x ≤ 2 ∧ x ≤ h ∧ h ≤ 5
instance (x h : Int) : Decidable (focus x h) := by unfold focus; infer_instance

def above (x h : Int) : Prop :=
  0 ≤ x ∧ x ≤ 2 ∧ (5 < h ∨ (x < 2 ∧ 4 < h))
instance (x h : Int) : Decidable (above x h) := by unfold above; infer_instance

def port (x h : Int) (d : Direction) : Prop :=
  (x=0 ∧ h=0 ∧ d=.north) ∨ (x=0 ∧ h=1 ∧ d=.east) ∨
  (x=0 ∧ h=3 ∧ d=.east) ∨ (x=2 ∧ h=2 ∧ d=.north)

def addr (x h : Int) := 8*x.toNat + h.toNat

def masks : List Nat := [
  0x0, 0x201, 0x3, 0xc, 0x200, 0xc0201, 0x20d, 0x2,
  0xc03, 0xf, 0xc0802, 0x203, 0x20c, 0xc0200, 0xc020d, 0x80001,
  0xc02, 0xe, 0xc0f, 0x9, 0xc0a03, 0xc080e, 0x202, 0xe03,
  0x20f, 0xc020b, 0xc0203, 0xc020c, 0x80000, 0x8000d, 0x80202, 0xc0e,
  0x8, 0xc09, 0x20a, 0xc0a02, 0xc0a0f, 0x80803, 0xc0808, 0xe02,
  0x20e, 0xe0f, 0x209, 0xc020a, 0xc0e0b, 0x8000b, 0xc0202, 0xc0e03,
  0xc020f, 0x80003, 0x8000c, 0x80201, 0x8020e, 0x80e02, 0xc08, 0xb,
  0xe0a, 0xc0a0e, 0x80802, 0xc0a09, 0x8080f, 0xc080b, 0xa00, 0xe0e,
  0x208, 0xe09, 0xc0209, 0xc0e0a, 0x8000a, 0x80c0b, 0xc0e02, 0xc020e,
  0x80002, 0xc0e0f, 0x80c03, 0x8000f, 0x8020d, 0x80200, 0x80208, 0x80a00,
  0x80e0e, 0xc0b, 0xa, 0xa08, 0xc0a08, 0x8080e, 0x80a03, 0x80809,
  0xc080a, 0xa03, 0xa0c, 0xe08, 0x20b, 0x809, 0xc0208, 0x80009,
  0x80c0a, 0x8020b, 0xc0a00, 0xc0e0e, 0x80c02, 0x8000e, 0x80203, 0xc0e09,
  0x80c0f, 0x8020c, 0x80a0c, 0x80e08, 0xc0a, 0xa0b, 0xc0a0b, 0x80808,
  0x80a0f, 0x80a02, 0x80a0a, 0xa02, 0xa0f, 0xe0b, 0x808, 0xa0a,
  0x80008, 0x8020a, 0x80e0b, 0xc0a0c, 0x80800, 0xc0e08, 0x80c0e, 0x80e03,
  0x8020f, 0xc0809, 0x80c09, 0xc0a0a, 0x8080b, 0x80a09, 0x80a0e, 0xa0e,
  0xa09, 0x80b, 0x80209, 0x80e0a, 0x8080c, 0x80a01, 0x80c08, 0x80e0f,
  0x8080a, 0x80a08, 0x80a, 0x80a0d, 0x80e09, 0x80a0b]

def scan : Nat → Nat → Int → Int → Direction → Bool → Bool
  | 0, _, _, _, _, _ => false
  | k+1, b, x, h, d, marked =>
    if above x h then true
    else if focus x h then
      let j := addr x h
      let e := turn (b.testBit j) d
      scan k (b ^^^ 2^j) (x+dx e) (h+dy e) e (marked || h==5)
    else if marked then false else if 2 < x then true else masks.contains b

def checks (b : Nat) :=
  scan 24 b 0 0 .north false && scan 24 b 0 1 .east false &&
  scan 24 b 0 3 .east false && scan 24 b 2 2 .north false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checked : masks.all checks = true := by decide +kernel

theorem start {x h : Int} {b : Nat} {d : Direction}
    (hp : port x h d) (hb : masks.contains b = true) :
    scan 24 b x h d false = true := by
  have he := List.all_eq_true.mp checked b (by simpa using hb)
  simp only [checks,Bool.and_eq_true] at he
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact he.1.1.1
  · exact he.1.1.2
  · exact he.1.2
  · exact he.2

variable {A Y : Int} {a : Board} {p : Point} {b : Nat}

def Tracks (A Y : Int) (a : Board) (b : Nat) :=
  ∀ p, focus (p.1-A) (weight p-Y) →
    a p = b.testBit (addr (p.1-A) (weight p-Y))

theorem Tracks.bump (ha : Tracks A Y a b) (hp : focus (p.1-A) (weight p-Y)) :
    Tracks A Y (flip a p) (b ^^^ 2^addr (p.1-A) (weight p-Y)) := by
  intro r hr
  have he : addr (p.1-A) (weight p-Y) = addr (r.1-A) (weight r-Y) ↔ r = p := by
    constructor
    · intro h
      unfold focus weight at hp hr
      unfold addr weight at h
      apply Prod.ext <;> omega
    · intro h; rw [h]
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ha r hr]
  by_cases h : r=p
  · subst r; simp
  · simp [flip_other _ h,mt he.mp h]

theorem Tracks.keep (ha : Tracks A Y a b) (hp : ¬focus (p.1-A) (weight p-Y)) :
    Tracks A Y (flip a p) b := by
  intro r hr
  rw [flip_other _ (by intro h; subst r; contradiction : r ≠ p),ha r hr]

end LangtonsAnt.Oblique.Crown
