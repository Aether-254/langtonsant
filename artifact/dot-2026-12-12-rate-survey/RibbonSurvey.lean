import RibbonStamp

/-!
# Reconstruction from one historical rectangle and a previous tag
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- Only rectangle data: a complete survey at the portal and a two-bit
tag of the survey one move earlier. No position or heading input. -/
def Survey.recover (f : Survey) (tag : Fin 4) : Beacon :=
  let q := f.bearing tag
  ⟨q,f q-8,f q.left-7⟩

def readSurvey (s : State) (a b c d : Int) (T : Nat) : Beacon :=
  (survey s a b c d T).recover (survey s a b c d (T-1)).stamp

variable {s : State} {a b c d : Int} {t : Nat}

theorem EndPanel.survey_eq (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    readSurvey s a b c d (t+417)=observe s t := by
  have hm : record s a b c d (t+416)=true :=
    (h.base 416 (by decide)).mpr (by unfold beat;omega)
  have hh := Survey.direction hm
  have hx := marked hm
  have hy := h.side proof hs hw
  have hd := (h.base.bearings proof hs hw).1
  have hc := h.coordinates proof hs hw
  dsimp only at hy hc
  rw [show t+416+1=t+417 by omega] at hh hx
  rw [readSurvey,Survey.recover,show t+417-1=t+416 by omega,hh]
  dsimp only [survey,observe]
  rw [hx,hy,hd]
  rw [hc.1,hc.2,Int.add_sub_cancel,Int.add_assoc]
  rw [show (2:Int)+5=7 by decide,Int.add_sub_cancel]

theorem EndPanel.survey_forecast (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Forecasts s (t+417) (readSurvey s a b c d (t+417)) := by
  rw [h.survey_eq proof hs hw]
  exact h.predict proof hs hw

theorem Probe.compact_survey (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : checkEnd (bits s a b c d t)=true) :
    Forecasts s (t+417) (readSurvey s a b c d (t+417)) :=
  ((recover_broad hs hw).mp h).survey_forecast proof hs hw

theorem Probe.bare_survey (proof : Plans)
    (hs : InkRectangle s a b c d) (h : bare (bits s a b c d t)=true) :
    Forecasts s (t+2291) (readSurvey s a b c d (t+2291)) :=
  compact_survey proof hs (bare_iff.mp h).1.broad (bare_iff.mp h).2

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.survey_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.survey_forecast
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_survey
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_survey
