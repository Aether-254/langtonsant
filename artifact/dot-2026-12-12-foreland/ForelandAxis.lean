import ForelandCrop
import Symmetry

/-!
# Rotate a single fresh-axis estimate on the same clipped board

The axis hypothesis is fully generic in the input state and
uses a genuinely white half-plane, not just two vacant axes.
Its numerical discharge is kept separate.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def EastClock : Prop :=
  ∀ {u : State} {X : Int}, u.pos.1<X → (∀ p : Point, X≤p.1 → u.board p=false) →
    ∀ N : Nat, 42*((run u N).pos.1-X)≤(N:Int)+279

def charge (B : Nat) := 42*((B+1)/2+1)+279

theorem rot_box (r : Direction) (p q : Point) :
    box (rotatePoint r p) (rotatePoint r q)=box p q := by
  have neg (x y : Int) : (-x - -y).natAbs=(x-y).natAbs := by omega
  cases r <;> simp only [box,rotatePoint,neg] <;> first | rfl | apply Nat.max_comm

theorem vacant (r : Direction) (s : State) (B : Nat) (p : Point)
    (l : (rotatePoint r s.pos).1+(((B+1)/2:Nat):Int)+1≤p.1) :
    (rotateState r (crop s B)).board p=false := by
  apply Bool.eq_false_iff.mpr
  intro w
  have m := crop_support s B (rotatePoint (inverseRotation r) p) w
  rw [←rot_box r,inverse_rotatePoint] at m
  have q := (Nat.max_le.mp m).1
  omega

theorem Early.axis (e : Early s N B) (u : EastClock) (r : Direction) :
    42*((rotatePoint r (run s N).pos).1-(rotatePoint r s.pos).1)≤(N:Int)+charge B := by
  have w := u (u:=rotateState r (crop s B))
    (X:=(rotatePoint r s.pos).1+(((B+1)/2:Nat):Int)+1) (by
    change (rotatePoint r s.pos).1<_
    omega) (vacant r s B) N
  rw [rotate_run] at w
  simp only [rotateState,(e.copy (Nat.le_refl N)).1] at w
  unfold charge
  omega

#print axioms rot_box
#print axioms vacant
#print axioms Early.axis
end LangtonsAnt.Foreland
