import RibbonThin

/-!
# The two finite routes suffice for a 464-bit trigger

The statement is conditional on the same pair of finite directed
rosters as the original Eight compilation. The smaller domain of
observations changes no numerical indices. This module does not
infer Routes from the weaker read-only conclusion Eight.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Paint

def Routes : Prop := Route true false initial 8 ∧ Route true true initial 8

theorem Routes.eight (h : Routes) : Eight := Paint.eight h.1 h.2

namespace Paint
open Deck
variable {s : State} {j T k n : Nat} {z pos : Bool} {d : Deck}

private theorem stop_thin {z pos : Bool} {d : Deck}
    (h : d.Cleared z pos 6 0 (stencil (!pos)))
    (ha : ThinArc s j z) (hs : (chart s j z).positive=pos) (hd : d.EntryAt s j z) :
    ∀ i<104, readColor s (j+duration z+i)=standardColor (95+i) := by
  obtain ⟨e,X,Y,he,hg,ht⟩ := h.advance ha hs hd
  have hp : (chart s (j+duration z) (!z)).positive= !pos := by
    rw [ha.transpose,Chart.next_positive (perpendicular _ _ _),hs]
  rw [←hp] at ht
  have hh := sealed_block (perpendicular _ _ _) rfl (begin_u _ _ _) he (thin_blank ha) hg ht
  intro i hi
  rw [readColor,run_add s (j+duration z)]
  exact hh i hi

theorem Route.thin_reads (h : Route z pos d n)
    (hw : ∀ i<8, ThinArc s (clock T i) (kind i)) (hk : k+n=8) (hz : kind k=z)
    (hs : (chart s (clock T k) z).positive=pos) (hd : d.EntryAt s (clock T k) z) :
    ∀ i<104, readColor s (T+416+i)=standardColor (95+i) := by
  induction h generalizing k with
  | @terminal z pos d h =>
    have h' := hw k (by omega)
    rw [hz] at h'
    have ht : clock T k+duration z=T+416 := by
      rw [←hz,←clock_step,show k+1=8 by omega,clock_eight]
    rw [←ht]
    exact stop_thin h h' hs hd
  | @forward z pos d e n h _ ih =>
    have ha := hw k (by omega)
    rw [hz] at ha
    obtain ⟨D,X,Y,he,hg,ht⟩ := h.advance ha hs hd
    refine ih (k:=k+1) (by omega) (by rw [kind_step,hz]) ?_ ?_
    · rw [clock_step,hz,ha.transpose,Chart.next_positive (perpendicular _ _ _),hs]
    rw [clock_step,hz]
    exact enter he hg ht
  | vacuous h =>
    obtain ⟨g,_,hg,_⟩ := hd
    omega

end Paint

variable {s : State} {a b c d : Int} {t : Nat}

theorem Shorter.reads (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ i<104, readColor s (t+417+i)=standardColor (95+i) := by
  have hd := start (h.first hs hw)
  have hh := h.thin hs hw
  cases he : (chart s (clock (t+1) 0) true).positive
  · exact proof.1.thin_reads hh (k:=0) rfl rfl he hd
  exact proof.2.thin_reads hh (k:=0) rfl rfl he hd

theorem Shorter.portal (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Portal (view (run s (t+417))) := by
  have hb := thin_blank (h.thin hs hw 7 (by decide))
  rw [show clock (t+1) 7+duration (kind 7)=t+417 by simp [clock,kind,duration],
    show (!kind 7)=true by decide] at hb
  exact last_portal hb (fun i hi => h.reads proof hs hw i (by omega))

theorem Shorter.physical (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let v := drift (run s (t+417)).dir
    HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  obtain ⟨ha,hb⟩ := (h.portal proof hs hw).physical
  refine ⟨?_,hb.of_run⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := ha r (Nat.zero_le _)
  rw [←run_add,←run_add,Nat.add_assoc (t+417) r 104 |>.symm] at hh
  exact hh

theorem Shorter.standard (h : Shorter s a b c d t) (proof : Routes)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+426) v :=
  ⟨_,drift_ok _,(h.physical proof hs hw).2⟩

theorem shorter_iff (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, Broad s a b c d t ∧ Shorter s a b c d t) ↔
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,hw,h⟩
    exact ⟨_,h.standard proof hs hw⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨t,_,⟨ht,hx,hy⟩,hh⟩ := late_samples (signal_of_standard h a b c d) 0
  have hm (z : Bool) : 37≤floorSize z := by cases z <;> decide
  exact ⟨t,⟨ht,Nat.le_trans (hm _) hx,Nat.le_trans (hm _) hy⟩,fun i hi => hh i (by omega)⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Routes.eight
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Route.thin_reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.portal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.physical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Shorter.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.shorter_iff
