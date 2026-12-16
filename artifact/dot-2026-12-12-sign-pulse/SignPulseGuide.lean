import SignPulseCheck
import SignTraceDelta

/-!
# Exact deadlines for the first guide period

Black at t is tested at the point queried later at j, not at
the point's color at that later query. The barrier controls
all j≥cut t, not only the finite coordinate rows.
-/

namespace LangtonsAnt.SignTrace.Pulse
open LangtonsAnt.Onset (guide guide_reads)
open Delta (EndAt atSite)

theorem ink (t j : Nat) :
    atSite guide t j=true ↔ pos j∈(highwaySeed.run t).black := by
  rw [atSite,site]
  change (run highwaySeed.toState t).board _=true ↔ _
  rw [←FiniteState.toState_run]
  simp [FiniteState.toState]

theorem guide_end {i : Nat} (hi : i<104) : EndAt guide i (cut i) := by
  obtain ⟨hl,hu,hm,hb⟩ := chart hi
  refine ⟨by omega,?_,fun _ => (ink _ _).mpr hm⟩
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  have := hb _ ((ink _ _).mp h)
  have := barrier j (by omega)
  omega

variable {s z : State}

theorem coupled (hp : s.pos=z.pos) (hd : s.dir=z.dir) (he : readColor s=readColor z)
    (t j : Nat) : atSite s t j=atSite z t j := by
  have hb := (Dormant.query_iff hp hd).mp he j
  have hi := (Dormant.prefix_link (n:=j) hp hd (fun i _ => congrFun he i)).1
  have hh := (Dormant.prefix_link (n:=t) hp hd (fun i _ => congrFun he i)).2.2
  rw [atSite,atSite,←hi]
  exact (hh _).mpr hb

def copy (s : State) := translate s.pos (rotateState s.dir guide)

theorem aligned (s : State) :
    s.pos=(copy s).pos ∧ s.dir=(copy s).dir := by
  cases he : s.dir <;> simp [copy,translate,guide,highwaySeed,FiniteState.toState,
    rotateState,rotatePoint,rotateDir,he,Direction.right,Direction.left]

theorem fixed (s : State) (t j : Nat) : atSite (copy s) t j=atSite guide t j := by
  rw [atSite,atSite,copy,translate_run,translate_run,rotate_run,rotate_run]
  simp only [translate,rotateState,subPoint_addPoint,rotatePoint_inverse]

theorem transfer (h : ∀ i, readColor s i=standardColor i) (t j : Nat) :
    atSite s t j=atSite guide t j := by
  have he : readColor s=readColor (copy s) := by
    funext i
    rw [copy,translate_readColor,rotate_readColor,guide_reads,h]
  exact (coupled (aligned s).1 (aligned s).2 he t j).trans (fixed _ _ _)

end LangtonsAnt.SignTrace.Pulse
