import ArcCheck
import BrinkReplay
import TiltTrim

/-! Extended replay from the actual launch, with a separate flip mask.
Cells outside the ordinary tape are justified by prior visits alone. -/
namespace LangtonsAnt.Twelve.Energy.Arc
open WhiteBarrier (move_x move_y)

variable {s : State} {up : Bool} {X B : Int} {a : Board} {p : Point}
  {q z b t k : Nat}

def Tracks (up : Bool) (X B : Int) (z : Nat) (a : Board) (b : Nat) : Prop :=
  ∀ p : Point, focus up (p.1-X) (weight p-B) →
    a p = (original z (p.1-X) (weight p-B) ^^ b.testBit (addr (p.1-X) (weight p-B)))

theorem Tracks.bump (ha : Tracks up X B z a b) (hp : focus up (p.1-X) (weight p-B)) :
    Tracks up X B z (flip a p) (b ^^^ (1 <<< addr (p.1-X) (weight p-B))) := by
  intro r hr
  have he : addr (p.1-X) (weight p-B) = addr (r.1-X) (weight r-B) ↔ r = p := by
    constructor
    · intro h
      unfold addr weight at h
      cases up <;> simp only [focus,Bool.false_eq_true,↓reduceIte,weight] at hp hr <;>
        apply Prod.ext <;> omega
    · intro h; rw [h]
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : r=p
  · subst r; simp [ha p hp]
  · simp [flip_other _ h,mt he.mp h,ha r hr]

theorem tracks_zero (fresh : ∀ p : Point, X ≤ p.1 → s.board p=false)
    (past : Brink.Past X s (X+1) B t) (hz : Tape (X+1) B (run s t).board z) :
    Tracks up X B z (run s t).board 0 := by
  intro p hp
  have hx : X ≤ p.1 ∧ (X < p.1 ∨ weight p < B) := by
    cases up <;> simp only [focus,Bool.false_eq_true,↓reduceIte] at hp <;> omega
  simp only [original,Nat.zero_testBit,Bool.xor_false]
  split
  · rw [show p.1-X-1=p.1-(X+1) by omega]
    exact hz p (by omega) (by omega) (by omega)
  · rw [Oblique.Tilt.untouched (s:=s) (p:=p) (t:=t) ?_,fresh p hx.1]
    intro j hj he
    have h := past j hj (by rw [he]; exact hx.1)
    rw [he] at h
    omega

def Safe (up : Bool) (s : State) (X B : Int) (q : Nat) : Prop :=
  ∀ i, ¬blocked up q ((run s i).pos.1-X) (weight (run s i).pos-B)

theorem no_scan (g : Safe up s X B q) (ha : Tracks up X B z (run s t).board b)
    (hk : scan up q z k b ((run s t).pos.1-X) (weight (run s t).pos-B)
      (run s t).dir = true) : False := by
  induction k generalizing t b with
  | zero => contradiction
  | succ k ih =>
    rw [scan,ite_eq_right (g t)] at hk
    split at hk
    next hp =>
      apply ih (t:=t+1) (ha.bump hp)
      change scan up q z k _ ((step (run s t)).pos.1-X)
        (weight (step (run s t)).pos-B) (step (run s t)).dir = true
      simp only [step,move_x,move_y,ha _ hp]
      rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
      rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
      exact hk
    next => contradiction

theorem no_retry {r : Item} (g : Safe up s X B r.q)
    (fresh : ∀ p : Point, X ≤ p.1 → s.board p=false)
    (past : Brink.Past X s (X+1) B t)
    (hx : (run s t).pos.1 = X+1) (hd : (run s t).dir = .east)
    (hz : Tape (X+1) B (run s t).board r.z) :
    retry up r (weight (run s t).pos-B) ≠ true := by
  intro h
  apply no_scan (k:=800) g (tracks_zero fresh past hz)
  rw [hd,show (run s t).pos.1-X=1 by omega]
  exact h

#print axioms no_retry
end LangtonsAnt.Twelve.Energy.Arc
