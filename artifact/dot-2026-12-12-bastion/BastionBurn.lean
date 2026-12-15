import MirrorTracks
import BarrierTree

/-! The first eastern exit at height eleven knows the entire part of the
board that it can read: for heights 0 through 10 use the mirrored tape.
For other heights use fresh black. Keep a separate bit mask for the
subsequent flips, including those outside the original tape. -/
namespace LangtonsAnt.Oblique.Bastion
open WhiteBarrier Mirror

def valid (x h : Int) : Prop :=
  0 ≤ x ∧ -1 ≤ h ∧ h ≤ 12 ∧ (0 < x ∨ h = -1)
instance (x h : Int) : Decidable (valid x h) := by unfold valid; infer_instance

def breach (x h : Int) : Prop :=
  0 ≤ x ∧ (h < -1 ∨ (x ≤ 6 ∧ 11 < h) ∨ (x ≤ 8 ∧ 12 < h))
instance (x h : Int) : Decidable (breach x h) := by unfold breach; infer_instance

def addr (x h : Int) := 14*x.toNat+(h+1).toNat
def source (z : Nat) (x h : Int) : Bool :=
  if 0 ≤ h ∧ h ≤ 10 then !(z.testBit (11*(x-1).toNat+h.toNat)) else true

def color (z b : Nat) (x h : Int) := source z x h != b.testBit (addr x h)

def scan (z : Nat) : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | k+1, b, x, h, d =>
    if breach x h then true
    else if valid x h then
      let e := turn (color z b x h) d
      scan z k (b ^^^ 2^addr x h) (x + dx e) (h + dy e) e
    else false

def fatal (z : Nat) := scan z 128 0 7 11 .east

variable {X B : Int} {s : State} {a : Board} {z b : Nat} {p : Point}

def Encoded (X B : Int) (a : Board) (z b : Nat) :=
  ∀ p, valid (p.1-X) (weight p-B) →
    a p = color z b (p.1-X) (weight p-B)

theorem Encoded.flip_at (ha : Encoded X B a z b)
    (hp : valid (p.1-X) (weight p-B)) :
    Encoded X B (flip a p) z (b ^^^ 2^addr (p.1-X) (weight p-B)) := by
  intro r hr
  have he : addr (p.1-X) (weight p-B) = addr (r.1-X) (weight r-B) ↔ r = p := by
    constructor
    · intro h
      unfold valid at hp hr
      unfold addr at h
      have hh : p.1=r.1 ∧ weight p=weight r := by omega
      unfold weight at hh
      apply Prod.ext <;> omega
    · intro h;rw [h]
  simp only [color,Nat.testBit_xor,Nat.testBit_two_pow,he]
  by_cases h : r=p
  · subst r
    rw [flip_same,ha _ hp]
    simp [color]
  · rw [flip_other _ h,ha _ hr]
    simp [color,h]

theorem encode (ht : Tape (X+1) B a z)
    (hf : ∀ p : Point, X ≤ p.1 → ¬ (B ≤ weight p ∧ weight p ≤ B+10) → a p = true) :
    Encoded X B a z 0 := by
  intro p hp
  unfold valid at hp
  simp only [color,source,Nat.zero_testBit,Bool.bne_false]
  split
  · rw [ht.read (by omega) (by omega) (by omega),show p.1-(X+1)=p.1-X-1 by omega]
  · exact hf p (by omega) (by omega)

def Clear (X B : Int) (s : State) :=
  ∀ n, ¬breach ((run s n).pos.1-X) (weight (run s n).pos-B)

theorem scan_sound {k : Nat} (hm : Encoded X B s.board z b)
    (hc : Clear X B s) (hs : scan z k b (s.pos.1-X) (weight s.pos-B) s.dir = true) :
    False := by
  induction k generalizing b s with
  | zero => contradiction
  | succ k ih =>
    have hn : ¬breach (s.pos.1-X) (weight s.pos-B) := hc 0
    rw [scan,ite_eq_right hn] at hs
    by_cases hv : valid (s.pos.1-X) (weight s.pos-B)
    · rw [ite_eq_left hv] at hs
      apply ih (s:=step s) (hm.flip_at hv)
      · intro n
        change ¬breach ((run (run s 1) n).pos.1-X) (weight (run (run s 1) n).pos-B)
        rw [←run_add]
        exact hc _
      · simp only [step,WhiteBarrier.move_x,WhiteBarrier.move_y,hm s.pos hv]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        exact hs
    · rw [ite_eq_right hv] at hs
      contradiction

theorem impossible (ht : Tape (X+1) B s.board z)
    (hf : ∀ p : Point, X ≤ p.1 → ¬ (B ≤ weight p ∧ weight p ≤ B+10) → s.board p = true)
    (hc : Clear X B s) (hx : s.pos.1 = X+7) (hh : weight s.pos-B = 11)
    (hd : s.dir = .east) (hs : fatal z = true) : False := by
  apply scan_sound (k := 128) (encode ht hf) hc
  rw [show s.pos.1-X=7 by omega,hh,hd]
  exact hs

end LangtonsAnt.Oblique.Bastion
