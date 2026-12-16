import BightLoop

/-!
# Exact boundary footprint of the KITE template

Below, `On x` is the boundary cell (x,−x). The protected tail
queries exactly the half-ray x≤−5 on this line. A finite check
is used separately for the first 290 reads.
-/
namespace LangtonsAnt.Pigment.Sill
open Fourteen
set_option maxHeartbeats 820000
variable {p : Point} {x : Int}

def On (x : Int) : Point := (x,-x)
def Need (x : Int) := x≤ -4 ∨ x= -2 ∨ x=1
def atLine (p : Point) := weight p≠0 ∨ p.1=0 ∨ Need p.1
instance (p : Point) : Decidable (atLine p) := by unfold atLine Need;infer_instance

def Probe :=
  (∀ j : Fin 290, atLine (Kite.starter.run j.val).pos) ∧
  (Kite.starter.run 6).pos=On 1 ∧ (Kite.starter.run 60).pos=On (-2) ∧
    (Kite.starter.run 144).pos=On (-4)
instance : Decidable Probe := by unfold Probe;infer_instance

theorem line (w : weight p=0) : p=On p.1 := by
  apply Prod.ext
  · rfl
  unfold weight at w
  change p.2= -p.1;omega

theorem rim (x : Int) : weight (On x)=0 := by change x + -x=0;omega

theorem placed {f : FiniteState} {i : Nat} (h : (f.run i).pos=p) : (run f.toState i).pos=p := by
  rw [←FiniteState.toState_run];exact h

theorem ray (x : Int) :
    (∃ k, (run Kite.starter.toState (290+k)).pos=On x) ↔ x≤ -5 := by
  have h := (Kite.entered Kite.checked.2.1).1
  rw [FiniteState.toState_run] at h
  have l := Fuse.live_iff (p:=rotatePoint .south (On x)) h
  have z : (run Kite.starter.toState 290).pos=(1,7) := placed Kite.checked.2.2.1
  have e (p q : Point) : rotatePoint .south p=rotatePoint .south q ↔ p=q := by
    constructor
    · intro a;have b := congrArg (rotatePoint (inverseRotation .south)) a
      simpa only [rotatePoint_inverse] using b
    exact congrArg _
  simp only [rotate_run,←run_add] at l
  simp only [rotateState,e,z] at l
  rw [←l]
  have a : weight (rotatePoint .south (On x))=0 := by
    simp only [weight,rotatePoint,On];omega
  have b : weight (rotatePoint .south (1,7))= -8 := by rfl
  rw [SeedLive,a,b]
  change -1≤ -x ∧ (-8:Int)-2≤0 ∧ (0:Int)≤ -8-2+10 ∧ 6≤(-x - -1).toNat ↔ _
  omega

theorem footprint (a : Probe) (x : Int) :
    (∃ k, (run Kite.starter.toState k).pos=On x) ↔ x=0 ∨ Need x := by
  constructor
  · rintro ⟨k,h⟩
    by_cases l : k<290
    · have v := a.1 ⟨k,l⟩
      change atLine (Kite.starter.run k).toState.pos at v
      rw [FiniteState.toState_run,h] at v
      exact Or.resolve_left v (not_not_intro (rim x))
    obtain ⟨i,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt l)
    have q := (ray x).mp ⟨i,h⟩
    exact .inr (.inl (by omega))
  rintro (rfl|m|rfl|rfl)
  · exact ⟨0,rfl⟩
  · by_cases l : x= -4
    · rw [l];exact ⟨144,placed a.2.2.2⟩
    obtain ⟨k,h⟩ := (ray x).mpr (by omega)
    exact ⟨290+k,h⟩
  · exact ⟨60,placed a.2.2.1⟩
  exact ⟨6,placed a.2.1⟩

#print axioms line
#print axioms rim
#print axioms ray
#print axioms footprint
end LangtonsAnt.Pigment.Sill
