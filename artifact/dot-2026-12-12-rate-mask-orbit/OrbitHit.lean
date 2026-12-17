import OrbitPhase
import RibbonRawBare

/-!
# One compact hit in a periodic mask forces the entire ordered signal and read name
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span Ribbon

def hit (l : List Bool) (r : Nat) :=
  Probe.checkEnd (fun i => atBit l (r+i))

variable {l w : List Bool} {r : Nat}

theorem accepts (h : scan l=some (phase r)) : hit l r=true := by
  rw [hit,Probe.checkEnd,List.all_eq_true]
  intro i _
  rw [beq_iff_eq,coord (scan_exact.mp h).2,tempo];rfl

theorem contact (proof : Plans) (h : Joint l w) (hh : hit l r=true) :
    scan l=some (phase r) ∧ w=Rapid.name (phase r) := by
  obtain ⟨v,T,hv,hw,hn,ha,ht⟩ := repeated h 4 37
  have hb : Broad v.s v.a v.b v.c v.d (T+r) :=
    ⟨Nat.le_trans hn (Nat.le_add_right _ _),hw _⟩
  have he : Probe.bits v.s v.a v.b v.c v.d (T+r)=fun i => atBit l (r+i) := by
    funext i
    change lamp v (T+r+i)=_
    rw [Nat.add_assoc]
    exact ha _
  have hc : Probe.checkEnd (Probe.bits v.s v.a v.b v.c v.d (T+r))=true := by rwa [he]
  obtain ⟨u,_,_,hs⟩ := (Probe.compact_sound proof hv hb hc).2
  exact ⟨late_phase h.1 ha hs,Rapid.recover h.2.1 ht hs (alignment T r)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.accepts
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.contact
