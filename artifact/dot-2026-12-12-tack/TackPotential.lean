import TackTransfer

/-!
# A potential for arbitrary two-level increments

X and Y are chart coordinates, not world coordinates. Debt counts
the negative part of ΔY. There is no monotonicity hypothesis on X.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
open Buoy (place)
set_option maxHeartbeats 890000
variable {s : State} {f : FiniteState} {r : Direction} {o p v : Point} {t u : Nat}

def X (r : Direction) (p : Point) := (rotatePoint (inverseRotation r) p).1
def Y (r : Direction) (p : Point) := (rotatePoint (inverseRotation r) p).2
instance (s : State) (t : Nat) (r : Direction) (p : Point) : Decidable (Ready s t r p) :=
  inferInstanceAs (Decidable (Sluice.profile s t r p 2=3))

def debt (r : Direction) (o p : Point) := (Y r o-Y r p).toNat
def energy (s : State) (t : Nat) (r : Direction) (p : Point) :=
  X r p - if Ready s t r p then 1 else 0

theorem coordinates (r : Direction) (p : Point) : Bight.level r p=X r p+Y r p := rfl

theorem shifted (r : Direction) (p v : Point) :
    X r (addPoint p v)=X r p+X r v ∧ Y r (addPoint p v)=Y r p+Y r v := by
  unfold X Y
  rw [rotatePoint_add]
  exact ⟨rfl,rfl⟩

theorem moved (r : Direction) (p v : Point) :
    X r (place r p v)=X r p+v.1 ∧ Y r (place r p v)=Y r p+v.2 := by
  unfold X Y place
  rw [rotatePoint_add,rotatePoint_inverse]
  exact ⟨rfl,rfl⟩

theorem pinpoint (h : X r p=X r o+v.1) (k : Y r p=Y r o+v.2) :
    p=place r o v := by
  have u : rotatePoint (inverseRotation r) p=rotatePoint (inverseRotation r) (place r o v) :=
    Prod.ext (h.trans (moved r o v).1.symm) (k.trans (moved r o v).2.symm)
  simpa only [inverse_rotatePoint] using congrArg (rotatePoint r) u

theorem forward_iff (d : Bight.level r p=Bight.level r o+2) :
    Forward r o p ↔ X r o≤X r p ∧ Y r o≤Y r p := by
  constructor
  · rintro (rfl|rfl|rfl) <;> simp only [(moved ..).1,(moved ..).2] <;> omega
  rintro ⟨x,y⟩
  rw [coordinates,coordinates] at d
  rcases (show X r p=X r o ∨ X r p=X r o+1 ∨ X r p=X r o+2 by omega) with b|b|b
  · exact .inl (pinpoint (by simp only;omega) (by simp only;omega))
  · exact .inr (.inl (pinpoint (by simp only;omega) (by simp only;omega)))
  exact .inr (.inr (pinpoint (by simp only;omega) (by simp only;omega)))

theorem energy_bounds (s : State) (t : Nat) (r : Direction) (p : Point) :
    X r p-1≤energy s t r p ∧ energy s t r p≤X r p := by
  unfold energy;split <;> omega

theorem Span.calm (z : Span f r t u o p) (cold : ¬Seen f.toState u r p)
    (a : Y r o≤Y r p) :
    energy f.toState u r p≤energy f.toState t r o := by
  by_cases x : X r o≤X r p
  · rcases z.forward ((forward_iff z.rise).mpr ⟨x,a⟩) cold with ⟨rfl,h⟩|⟨rfl,b,c⟩
    · unfold energy
      rw [(moved ..).1]
      by_cases y : Ready f.toState t r o
      · rw [ite_eq_left y,ite_eq_left (h y)];omega
      rw [ite_eq_right y];split <;> omega
    unfold energy
    rw [(moved ..).1,ite_eq_left c,ite_eq_right b];omega
  have v := energy_bounds f.toState t r o
  have w := energy_bounds f.toState u r p
  omega

theorem Span.potential (z : Span f r t u o p) (cold : ¬Seen f.toState u r p) :
    energy f.toState u r p≤energy f.toState t r o + 4*(debt r o p:Int) := by
  by_cases a : Y r o≤Y r p
  · have h := z.calm cold a
    omega
  have v := energy_bounds f.toState t r o
  have w := energy_bounds f.toState u r p
  have d := z.rise
  rw [coordinates,coordinates] at d
  unfold debt
  omega

#print axioms coordinates
#print axioms shifted
#print axioms moved
#print axioms pinpoint
#print axioms forward_iff
#print axioms energy_bounds
#print axioms Span.calm
#print axioms Span.potential
end LangtonsAnt.Pigment.Tack
