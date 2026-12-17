import GateScreen

/-!
# Padding any legitimate history box: both spans can be made arbitrarily wide
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span

def pad (v : View) (B : Nat) : View :=
  ⟨v.s,min v.a (v.b-B),v.b,min v.c (v.d-B),v.d⟩

/-- A property of the new observation only. Enlarging the box need
    not preserve early bits. -/
def Wide (v : View) (B : Nat) := ∀ t,
  B≤width v.s v.a v.b t ∧ B≤width (rotateState .east v.s) v.c v.d t

theorem cover {v : View} (hv : v.Legit) (B : Nat) : (pad v B).Legit := by
  intro p hp
  have hh := hv p hp
  dsimp only [pad]
  omega

private theorem lower (s : State) (a b : Int) (B t : Nat) :
    B≤width s (min a (b-B)) b t := by
  apply Nat.le_trans _ (width_mono _ _ _ (Nat.zero_le t))
  change B≤(max b s.pos.1 - -max (-(min a (b-B))) (-s.pos.1)).toNat
  omega

theorem wide (v : View) (B : Nat) : Wide (pad v B) B :=
  fun t => ⟨lower _ _ _ B t,lower _ _ _ B t⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.cover
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.wide
