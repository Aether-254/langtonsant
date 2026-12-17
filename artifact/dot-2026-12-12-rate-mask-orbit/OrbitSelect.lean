import OrbitLocal

/-!
# A finite circular search for the compact cyclic obstruction
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span.Ribbon Track.Spindle
set_option Elab.async false
attribute [local irreducible] hit

/-- A hit at offsets r+i uses the mask cyclically. It need not be
    contained in one copy of l. -/
def locate (l : List Bool) := (List.range l.length).find? (hit l)

def possible (l : List Bool) :=
  match locate l with
  | some r => scan l==some (phase r)
  | none => (Run.stream l).isSome

variable {l : List Bool} {r : Nat}

theorem picked (h : locate l=some r) : r<l.length ∧ hit l r=true :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),List.find?_some h⟩

theorem detected (h : Standard l) : (locate l).isSome=true := by
  obtain ⟨j,hj,he⟩ := h
  have hl : 104≤l.length := Nat.le_of_dvd (positive he) (multiple he)
  let r := (198-j)%104
  have hr : phase r=j := by dsimp [phase,r];omega
  rw [locate,List.find?_isSome]
  exact ⟨r,List.mem_range.mpr (by dsimp [r];omega),accepts (by
    rw [hr];exact scan_exact.mpr ⟨hj,he⟩)⟩

theorem hit_iff (proof : Plans) (ho : Occurs l) :
    (locate l).isSome=true ↔ Standard l := by
  refine ⟨?_,detected⟩
  intro hh
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hh
  exact ⟨_,scan_exact.mp ((positions proof ho).mp (picked hr).2)⟩

theorem possible_iff (proof : Plans) :
    possible l=true ↔ Occurs l := by
  rw [possible]
  split
  · rename_i r hr
    exact beq_iff_eq.trans (occurrence proof (picked hr).2).symm
  exact Run.stream_iff l

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.picked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.detected
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.hit_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.possible_iff
