import ImprintExact

/-!
# The read spelling and primitive root of any circuit, before testing acceptance
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

open Punch.Bright RootWord

variable {m : List Bool} {z k : Nat}

theorem positive (hc : Circuit (advance m) z k) : 0<m.length := by
  have hp := (graph_test hc).2.2.2.2.positive
  by_cases hn : m.length=0
  · simp [tick,hn,half] at hp
  omega

theorem timed (hc : Circuit (advance m) z k) :
    Timed (body m z) (stampAt m k) (label m z k) := by
  have hp := (graph_test hc).2.2.2.2
  let t := stampAt m k
  let P := tick (half m.length) k
  have hr : ReadPeriod P (readColor (run (body m z) t)) := by
    intro n
    rw [read_at,read_at,←Nat.add_assoc,hp.period (t+n)]
  have hx : atBit (label m z k)=readColor (run (body m z) t) := panel_exact hp.positive hr
  intro n
  rw [hx,read_at]

theorem actual (hc : Circuit (advance m) z k) : Audit.Written (label m z k) := by
  let f := ticket m z
  have hs : FiniteSupport f.toState.board := ⟨f.black,fun _ hp => of_decide_eq_true hp⟩
  exact ⟨by rw [label_size];exact (graph_test hc).2.2.2.2.positive,
    f.toState,hs,stampAt m k,timed hc⟩

theorem first_chunk (hc : Circuit (advance m) z k) :
    label m z k=reroot (panel (body m z) (tick (half m.length) k)) (stampAt m k) := by
  have hp := (graph_test hc).2.2.2.2
  let P := tick (half m.length) k
  have hh : Timed (body m z) 0 (panel (body m z) P) := by
    intro i
    rw [Nat.zero_add]
    exact congrFun (panel_exact hp.positive hp.period).symm i
  have he := (hh.move (by rw [panel_size];exact hp.positive) (stampAt m k)).block
  rw [phase_size,panel_size,Nat.zero_add] at he
  exact he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.positive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.timed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.actual
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.first_chunk
