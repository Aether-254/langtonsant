import BarrierTree

/-!
# Eleven-entry checker for a rank corridor

The bitset lane at x is indexed by a translated rank z:
z = ±x + 3y + constant. A pair starts with a horizontal heading,
turns vertically, then horizontally. All arithmetic on packed states is
natural; the corridor's slack of four prevents truncated subtraction
at either step. Rightward distance has no artificial ceiling.
-/
namespace LangtonsAnt.Oblique.Eleven
open WhiteBarrier

def low (wide : Bool) : Nat := if wide then 8 else 4
def high (wide : Bool) : Nat := if wide then 41 else 39
def ports (q wide : Bool) : List Nat :=
  if q then
    if wide then [10,16,22,28,34,40] else [10,16,22,28,34]
  else
    if wide then [9,15,21,27,33,39] else [9,15,21,27,33]

def idx (x z : Nat) : Nat := 44*x+z

def rise (east : Bool) (b x z : Nat) : Bool := east == b.testBit (idx x z)
def vz (north : Bool) (z : Nat) := if north then z+3 else z-3
def along (north : Bool) (b x z : Nat) : Bool := north != b.testBit (idx x z)
def hz (q east : Bool) (z : Nat) := if q == east then z+1 else z-1
def bump (b x z : Nat) := b ^^^ 2^(idx x z)
def bad (wide : Bool) (z : Nat) : Bool := z < low wide || high wide < z

def scan (q wide : Bool) (good : Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _ => false
  | f+1, b, x, z, e =>
    let n := rise e b x z
    let v := vz n z
    if bad wide v then true
    else
      let c := bump b x z
      let a := along n c x v
      let w := hz q a v
      if bad wide w then true
      else
        let r := bump c x v
        if a then scan q wide good f r (x+1) w true
        else if x = 0 then good r
        else scan q wide good f r (x-1) w false

def key (b n : Nat) := 16*b+n

def allowed (T : MaskTree) (n b : Nat) : Bool := if n = 11 then true else T.has (key b n)

def valid (q wide : Bool) (T : MaskTree) (k : Nat) :=
  (ports q wide).all fun z =>
    scan q wide (allowed T (k%16+1)) 180 (k/16) 0 z true

def Safe (q wide : Bool) (good : Nat → Nat → Bool) :=
  good 0 0 = true ∧ ∀ n b, n < 11 → good n b = true → ∀ z ∈ ports q wide,
    ∃ f, scan q wide (good (n+1)) f b 0 z true = true

theorem safe_of_tree {q wide : Bool} {T : MaskTree} (hz : T.has 0 = true)
    (hc : T.all (valid q wide T) = true) : Safe q wide (allowed T) := by
  refine ⟨hz,?_⟩
  intro n b hn hb z h
  unfold allowed at hb
  rw [ite_eq_right (by omega)] at hb
  have hv := List.all_eq_true.mp (MaskTree.of_all hc hb) z h
  rw [show key b n%16 = n by unfold key; omega,
      show key b n/16 = b by unfold key; omega] at hv
  exact ⟨180,hv⟩

end LangtonsAnt.Oblique.Eleven
