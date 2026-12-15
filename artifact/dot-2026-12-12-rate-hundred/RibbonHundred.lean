import RibbonAnchor

/-!
# Sufficient physical triggers at 100 and 192 fixed probes

Both use the same staggered target. They do not purport to test
equality to all 464 bits under the abstract grammar.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Paint

def taps : List (Nat × Bool) :=
  lead.map (fun i => (2+i,true)) ++ hundred.map (fun i => (2394+i,pulse i))

def plain (w : Nat → Bool) := taps.all (fun q => w q.1 == q.2)

theorem taps_count : taps.length=192 := by
  have h : lead.length=92 := by decide +kernel
  rw [taps,List.length_append,List.length_map,List.length_map,h,kept.1]

variable {s : State} {a b c d : Int} {t : Nat}

theorem plain_iff :
    plain (bits s a b c d t)=true ↔
      first s a b c d t 23 ∧ scan (bits s a b c d (t+2394))=true := by
  rw [plain,taps,List.all_append,List.all_map,List.all_map]
  simp only [Bool.and_eq_true,List.all_eq_true,Function.comp_apply,beq_iff_eq,
    scan,mem_lead,bits,first,and_imp,Nat.add_assoc]

theorem of_watch {w : Nat → Bool} (h : watch w=true) : scan w=true := by
  rw [watch,List.all_eq_true] at h
  rw [scan,List.all_eq_true]
  exact fun i hi => h i (List.mem_filter.mp hi).1

theorem of_screen (h : screen (bits s a b c d t)=true) : plain (bits s a b c d t)=true :=
  plain_iff.mpr ⟨(screen_iff.mp h).1,of_watch (screen_iff.mp h).2⟩

theorem stagger (hs : InkRectangle s a b c d) (hw : Ready s a b c d t) :
    scan (bits s a b c d t)=true ↔ Stagger s a b c d t :=
  recover_inside (w:=bits s a b c d t) (grammar hs hw)

theorem scan_sound (proof : Routes) (hs : InkRectangle s a b c d) (hw : Ready s a b c d t)
    (h : scan (bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  have hh := (stagger hs hw).mp h
  exact ⟨hh.future proof hs hw.broad,_,drift_ok _,hh.physical proof hs hw.broad⟩

theorem plain_sound (proof : Routes) (hs : InkRectangle s a b c d)
    (h : plain (bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+2394+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+2811) 104 v ∧ StandardHighwayFrom s (t+2820) v :=
  scan_sound proof hs (plain_iff.mp h).1.ready (plain_iff.mp h).2

theorem scan_iff_standard (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, Ready s a b c d t ∧ scan (bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,hw,h⟩
    obtain ⟨v,hv,_,hh⟩ := (scan_sound proof hs hw h).2
    exact ⟨_,v,hv,hh⟩
  intro hh
  obtain ⟨t,hw,h⟩ := (iff_standard proof hs).mpr hh
  exact ⟨_,hw,of_watch h⟩

theorem plain_iff_standard (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, plain (bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨v,hv,_,hh⟩ := (plain_sound proof hs h).2
    exact ⟨_,v,hv,hh⟩
  intro hh
  obtain ⟨t,h⟩ := (screen_iff_standard proof hs).mpr hh
  exact ⟨_,of_screen h⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.taps_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.plain_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.of_screen
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.stagger
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.scan_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.plain_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.scan_iff_standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.plain_iff_standard
