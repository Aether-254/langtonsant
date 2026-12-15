import RibbonPortal

/-!
# Drift and exact start of the phase-95 highway

The returning pose already gives physical translation from time
zero. The specified standard-word phase starts at time nine.
-/

namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint

variable {s : State} {f : Chart}

private theorem pose_repeats {P : Nat} {v : Point}
    (hp : (run s P).pos=addPoint v s.pos) (hd : (run s P).dir=s.dir)
    (hc : ∀ n, readColor s (P+n)=readColor s n) :
    HighwayFrom s 0 P v := by
  have hh : ∀ n, readColor (run s P) n=readColor (translate v s) n := by
    intro n
    rw [translate_readColor]
    simpa only [readColor,run_add] using hc n
  intro n _
  have h := run_coupling (s:=run s P) (t:=translate v s) hp hd hh n
  rw [←run_add,Nat.add_comm P n,translate_run] at h
  refine ⟨h.1.trans ?_,h.2.1⟩
  apply Prod.ext <;> simp only [translate,addPoint] <;> omega

theorem Portal.highway (h : Portal s) : HighwayFrom s 0 104 (2,2) := by
  apply pose_repeats
  · rw [←h.finish.1,returns.1,←h.1.1]
    rfl
  · rw [←h.finish.2.1,returns.2.1,←h.1.2.1]
    rfl
  intro n
  rw [h.all_reads,h.all_reads,standardColor_eq_certifiedColor,standardColor_eq_certifiedColor]
  simp only [certifiedColor,show (95+(104+n))%104=(95+n)%104 by omega]

def drift (d : Direction) : Point := rotatePoint (inverseRotation (eastward d)) (2,2)

theorem drift_ok (d : Direction) : DiagonalDrift (drift d) := by
  cases d <;> simp [DiagonalDrift,drift,eastward,inverseRotation,rotatePoint]

theorem Portal.physical (h : Portal (view s)) :
    HighwayFrom s 0 104 (drift s.dir) ∧ StandardHighwayFrom s 9 (drift s.dir) := by
  have hw := h.highway.rotate (inverseRotation (eastward s.dir))
  rw [view,rotateState_inverse,Entry.center] at hw
  have hh := hw.translate s.pos
  have hc : addPoint s.pos (-s.pos.1,-s.pos.2)=(0,0) := by
    apply Prod.ext <;> simp [addPoint] <;> omega
  rw [translate_add,hc,translate_zero] at hh
  obtain ⟨_,_,_,hr⟩ := h.standard
  exact ⟨hh,fun n _ => hh n (Nat.zero_le _),hr⟩

theorem portal_physical (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) (hc : CorrectDots s) :
    HighwayFrom s 0 104 (drift s.dir) ∧ StandardHighwayFrom s 9 (drift s.dir) :=
  (portal_of_dots hf hs hd hu hv hb hc).physical

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.highway
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.drift_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.physical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.portal_physical
