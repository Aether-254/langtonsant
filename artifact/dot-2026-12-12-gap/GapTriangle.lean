import BarrierTree

/-!
A detector for the final five columns before a first record. The
columns have tracked heights 2,2,3,4,5. They can only be entered through
three southbound ports if all earlier levels were positive. A departure
through height zero must then be in the westernmost column.
-/
namespace LangtonsAnt.Oblique.Gap.Corner
open WhiteBarrier

def focus (x h : Int) : Prop :=
  0 ≤ x ∧ x ≤ 4 ∧ 0 ≤ h ∧ (h ≤ 2 ∨ h ≤ x+1)
instance (x h : Int) : Decidable (focus x h) := by unfold focus; infer_instance

def port (x h : Int) : Prop :=
  x=0 ∧ h=2 ∨ x=1 ∧ h=2 ∨ x=3 ∧ h=4

def addr (x h : Int) := 8*x.toNat+h.toNat

def masks : List Nat := [
  0x0, 0x4, 0x406, 0x10080000,
  0x402, 0x10080004, 0x40606, 0x10080406,
  0x1018080000, 0x40602, 0x10080402, 0x1018080004,
  0x1014020206, 0x100c0606, 0x10000006, 0x1018080406,
  0x1014020202, 0x100c0602, 0x10000002, 0x1018080402,
  0x10040206, 0x10180c0606, 0x1018000006, 0x10040202,
  0x10180c0602, 0x1018000002, 0x1018040206, 0x1018040202]

def scan : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | k+1, b, x, h, d =>
    if focus x h then
      if h = 0 then decide (x = 0)
      else
        let j := addr x h
        let e := turn (b.testBit j) d
        scan k (b ^^^ 2^j) (x + dx e) (h + dy e) e
    else if 4 < x then true else masks.contains b

def checks (b : Nat) :=
  scan 32 b 0 2 .south && scan 32 b 1 2 .south && scan 32 b 3 4 .south

set_option maxHeartbeats 3000000 in
theorem checked : masks.all checks = true := by decide +kernel

theorem start {x h : Int} {b : Nat} (hp : port x h) (hb : masks.contains b = true) :
    scan 32 b x h .south = true := by
  have he := List.all_eq_true.mp checked b (by simpa using hb)
  simp only [checks,Bool.and_eq_true] at he
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he.1.1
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

end LangtonsAnt.Oblique.Gap.Corner
