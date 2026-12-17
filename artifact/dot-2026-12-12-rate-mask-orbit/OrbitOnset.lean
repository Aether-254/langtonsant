import OrbitGate

/-!
# An aligned physical lock from the first available phase-92 start
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span.Ribbon
set_option Elab.async false

/-- Advance to phase 92, not necessarily via a later phase zero. -/
def wait92 (j : Nat) := (196-j)%104

theorem wait_bound (j : Nat) : wait92 j<104 := Nat.mod_lt _ (by decide)

variable {v : View} {T j r : Nat} {l : List Bool}

theorem first_panel (h : Pattern v T l) (he : scan l=some j) :
    Probe.bare (Probe.bits v.s v.a v.b v.c v.d (T+wait92 j))=true := by
  obtain ⟨hj,hr⟩ := scan_exact.mp he
  have ht := Probe.bare_accepts (restored h hr hj)
  have hs : Probe.bits v.s v.a v.b v.c v.d (T+wait92 j)=
      Probe.bits v.s v.a v.b v.c v.d (T+(104-j)+92) := by
    funext i
    change lamp v (T+wait92 j+i)=lamp v (T+(104-j)+92+i)
    rw [Nat.add_assoc,Nat.add_assoc T _ 92,Nat.add_assoc T,h,h]
    change atBit l _=atBit l _
    rw [coord hr,coord hr]
    have hk : (j+(wait92 j+i))%104=(j+(104-j+92+i))%104 := by
      unfold wait92;omega
    simp only [expected,hk]
  exact (congrArg Probe.bare hs).trans ht

theorem onset (proof : Plans) (hv : v.Legit) (h : Pattern v T l) (he : scan l=some j) :
    let t := T+wait92 j
    ∃ u, DiagonalDrift u ∧ HighwayFrom v.s (t+2291) 104 u ∧
      StandardHighwayFrom v.s (t+2300) u :=
  (Probe.bare_sound proof hv (first_panel h he)).2

theorem applied (proof : Plans) (hv : v.Legit) (hl : 0<l.length)
    (h : Pattern v T l) (hh : hit l r=true) :
    let t := T+wait92 (phase r)
    ∃ u, DiagonalDrift u ∧ HighwayFrom v.s (t+2291) 104 u ∧
      StandardHighwayFrom v.s (t+2300) u :=
  onset proof hv h ((occurrence proof hh).mp ⟨hl,v,T,hv,h⟩)

theorem deadline (proof : Plans) (hv : v.Legit) (hl : 0<l.length)
    (h : Pattern v T l) (hh : hit l r=true) :
    ∃ U u, U≤T+2394 ∧ DiagonalDrift u ∧ HighwayFrom v.s U 104 u ∧
      StandardHighwayFrom v.s (U+9) u := by
  obtain ⟨u,hu,ht,hs⟩ := applied proof hv hl h hh
  have hw := wait_bound (phase r)
  exact ⟨_,u,by omega,hu,ht,hs⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.wait_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.first_panel
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.onset
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.applied
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.deadline
