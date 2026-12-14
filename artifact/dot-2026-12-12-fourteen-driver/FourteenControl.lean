import FourteenBelief
import FourteenReturnMode

/-!
# A semantic interface for a span-fourteen energy table

A stage has one visible suffix, a launch label, and two twelve-bit
western masks. The relation can overapproximate all three. A transfer
may project the cut east by d pairs only if its next budget plus d is
at most its previous budget. At zero projection the induction measure
is still time to the far observation. No claim about actual realization
of a listed pair of western masks is required.
-/
namespace LangtonsAnt.Fourteen

open Corner
set_option maxHeartbeats 0

/-- Good b a l r q: visible b, launch a, low mask l, high mask r,
    and q remaining pairs. -/
abbrev Good := Nat → Nat → Nat → Nat → Nat → Prop

def Starts (high : Bool) (F : Frontier) : Prop :=
  ∃ Q : Exterior, Closed high Q F ∧ Q 0

def Transfer (high : Bool) (m b h d : Nat) (F : Frontier) : Prop :=
  ∃ Q : Exterior, Closed high Q F ∧
    Holds high Q F (project high d b m) (((h/2:Nat):Int)-d)
      (((h/2:Nat):Int)+1+d) .north

def Continue (G : Good) (a l r q b h : Nat) : Prop :=
  ∃ d : Nat, d<q ∧ ∃ L R : Frontier,
    Transfer false l b h d L ∧ Transfer true r b h d R ∧
    ∀ f u v, 1≤f → f≤14 → permit a h d f=true → L f u → R f v →
      G (b >>> (15*d)) f u v (q-d)

def Route (G : Good) (b a l r q : Nat) : Prop :=
  ∃ k fuel : Nat, 0<k ∧ k≤q ∧ replay fuel b (entrance a) k ≠ .timeout ∧
    ∀ z h, replay fuel b (entrance a) k=.west z h →
      h≤13 → h%2=1 → Continue G a l r k z h

def Control (q : Nat) : Prop :=
  ∃ G : Good,
    (∀ b a l r k, G b a l r k → 1≤a → a≤14 → Route G b a l r k) ∧
    ∃ L R : Frontier, Starts false L ∧ Starts true R ∧
      ∀ f u v, 1≤f → f≤14 → f%2=0 → L f u → R f v → G 0 f u v q

variable {X B : Int} {s : State} {high : Bool} {m n t b h d : Nat} {F : Frontier}

theorem Segment.visible (S : Segment X B s n) (hv : Visible X B s.board b) :
    Visible X B (run s n).board b := by
  induction n generalizing s with
  | zero => exact hv
  | succ n ih =>
    rw [←step_add]
    exact ih (tail S) (vis_flip hv (western S (by omega)))

theorem Starts.follow (hs : Starts high F) (S : Segment X B s n) (hn : 0<n)
    (hw : s.pos.1<X-3) (fresh : ∀ p : Point, X-3 ≤ p.1 → s.board p=false) :
    ∃ z, Hidden high X B (run s n).board z ∧ F (shot B (run s n)) z := by
  obtain ⟨Q,C,hq⟩ := hs
  have hx := band S
  have ho : ¬Inside high (xx X s.pos) (yy X B s.pos) := by
    unfold xx at hx
    cases high <;> simp only [Inside,xx,Bool.false_eq_true,↓reduceIte] <;> omega
  refine observer C S hn (hidden_zero fresh high)
    ⟨Ready.of_exterior hq (western S hn) ho,?_⟩
  intro _ hp
  unfold xx at hp hx
  omega

theorem Transfer.follow (ht : Transfer high m b h d F)
    (hw : WestAt X B s t b h)
    (S : Segment (X+d) B (run s t) n) (hn : 0<n)
    (hm : Hidden high X B s.board m) :
    ∃ z, Hidden high (X+d) B (run (run s t) n).board z ∧ F (shot B (run (run s t) n)) z := by
  obtain ⟨Q,C,hh⟩ := ht
  refine observer C S hn ((hm.west hw).projected hw.2.2.2.2.1 d) ?_
  have hx : xx (X+d) (run s t).pos = ((h/2:Nat):Int)-d := by
    rw [hw.2.2.1];simp only [westPoint,xx];omega
  have hy : yy (X+d) B (run s t).pos = ((h/2:Nat):Int)+1+d := by
    rw [hw.2.2.1];simp only [westPoint,yy];omega
  unfold Belief
  rw [hx,hy,hw.2.2.2.1]
  exact hh

end LangtonsAnt.Fourteen
