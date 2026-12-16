import WeaveMax

/-!
# The phase-correct label and stamp directly from a certified list of compressed vertices
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

/-- Use the ordered list of k source vertices, decoding only the
    samples at 0,d,2d,... where d=floor(M/L); trim the final chunk to P and align its phase. -/
def ordered (m : List Bool) (k : Nat) (xs : List Nat) :=
  reroot (gatherAt m (stride m) k (select m xs k)) (stampAt m k)

/-- Pure transcript decoding and geometry after the indices are known. -/
def emit (m : List Bool) (k : Nat) (xs : List Nat) :=
  Imprint.agrees m (ordered m k xs)

variable {m l : List Bool} {z k : Nat} {xs : List Nat}

theorem panel_eq (hc : Circuit (advance m) z k) (hs : xs=chain (advance m) k z) :
    let P := tick (half m.length) k
    let t := panel (body m z) P
    xs.length=k ∧ gather m xs=t ∧ t.length=P ∧
      (select m xs k).length=packets m k ∧ gatherAt m (stride m) k (select m xs k)=t := by
  obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hc
  subst xs
  obtain ⟨ha,hb,hc,hd⟩ := from_chain hx k
  exact ⟨ha,hb,panel_size _ _,hc,hd⟩

theorem label_eq (hc : Circuit (advance m) z k) (hs : xs=chain (advance m) k z) :
    ordered m k xs=label m z k ∧ (ordered m k xs).length=tick (half m.length) k := by
  rw [ordered,(panel_eq hc hs).2.2.2.2,Imprint.first_chunk hc,phase_size,panel_size]
  exact ⟨rfl,rfl⟩

theorem fallback (hc : Circuit (advance m) z k) (hs : xs=chain (advance m) k z) :
    emit m k xs=Imprint.replay m z k := by
  rw [emit,(label_eq hc hs).1,Imprint.first_chunk hc]
  rfl

theorem terminal (hc : Circuit (advance (shrink l)) z k)
    (hs : xs=chain (advance (shrink l)) k z) :
    emit (shrink l) k xs=true ↔ Stamp (shrink l) z k := by
  rw [fallback hc hs]
  exact Imprint.exact_check hc

theorem reject (hc : Circuit (advance (shrink l)) z k)
    (hs : xs=chain (advance (shrink l)) k z) :
    emit (shrink l) k xs=false ↔ ¬Accept (shrink l) z k := by
  rw [←Bool.not_eq_true,terminal hc hs,Accept,and_iff_right hc]

theorem stamp :
    Accept (shrink l) z k ↔ Circuit (advance (shrink l)) z k ∧
      emit (shrink l) k (chain (advance (shrink l)) k z)=true :=
  ⟨fun h => ⟨h.1,(terminal h.1 rfl).mpr h.2⟩,fun h => ⟨h.1,(terminal h.1 rfl).mp h.2⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.panel_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.label_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.fallback
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.terminal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.reject
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.stamp
