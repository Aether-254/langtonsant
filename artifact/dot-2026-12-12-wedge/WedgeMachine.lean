import BarrierTree

/-!
# A deeper lower triangle

Before first reaching the next column, use the last ten columns
numbered 0 through 9. If the ant arrives for the first time at height
zero, it cannot do so in columns 5 through 9. Only the part of this
region on or below the main staircase needs to be tracked.
-/
namespace LangtonsAnt.Oblique.Wedge.Corner
open WhiteBarrier

def focus (x h : Int) : Prop := 0 ≤ h ∧ h ≤ x ∧ x ≤ 9
instance (x h : Int) : Decidable (focus x h) := by unfold focus; infer_instance

def port (x h : Int) : Prop :=
  x = h ∧ (h = 0 ∨ h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 8)

def addr (x h : Int) := 10*x.toNat+h.toNat

def scan (good : Nat → Bool) : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | k+1, b, x, h, d =>
    if focus x h then
      if h = 0 then decide (x < 5)
      else
        let j := addr x h
        let e := turn (b.testBit j) d
        scan good k (b ^^^ 2^j) (x + dx e) (h + dy e) e
    else if 9 < x then true else good b

def checks (good : Nat → Bool) (b : Nat) :=
  scan good 80 b 2 2 .south && scan good 80 b 4 4 .south &&
  scan good 80 b 6 6 .south && scan good 80 b 8 8 .south

def Safe (good : Nat → Bool) : Prop :=
  good 0 = true ∧ ∀ b, good b = true → checks good b = true

theorem via_tree {t : MaskTree} (hz : t.has 0 = true)
    (ht : t.all (checks (fun b => t.has b)) = true) : Safe (fun b => t.has b) :=
  ⟨hz,fun _ hb => MaskTree.of_all ht hb⟩

theorem start {x h : Int} {b : Nat} {good : Nat → Bool} (hs : Safe good)
    (hp : port x h) (hb : good b = true) :
    scan good 80 b x h .south = true := by
  have he := hs.2 b hb
  simp only [checks,Bool.and_eq_true] at he
  rcases hp with ⟨rfl,rfl|rfl|rfl|rfl|rfl⟩
  · rfl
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

end LangtonsAnt.Oblique.Wedge.Corner
