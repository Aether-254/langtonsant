import RibbonCounted

/-!
# A sparse 204-query trigger with no width or time guard

The executable test consumes 92 prescribed ones from a lead-in and
the 112 probes of the later panel. It does not check all the zeros
in the lead-in, nor does it assert that those zeros are present.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Paint

def lead : List Nat :=
  (List.range 23).flatMap fun k => [104*k,104*k+14,104*k+47,104*k+57]

def script : List (Nat × Bool) :=
  lead.map (fun i => (2+i,true)) ++ probes.map (fun i => (2394+i,pulse i))

def screen (w : Nat → Bool) : Bool := script.all (fun q => w q.1 == q.2)

theorem length : script.length=204 := by
  have h : lead.length=92 := by decide +kernel
  rw [script,List.length_append,List.length_map,List.length_map,h,count.1]

theorem mem_lead {i : Nat} : i∈lead ↔ i<104*23 ∧ beat i := by
  simp [lead,beat]
  constructor
  · rintro ⟨k,hk,hi⟩
    omega
  intro hi
  exact ⟨i/104,by omega,by omega⟩

theorem bounds : ∀ q∈script, 2≤q.1 ∧ q.1<2858 := by
  intro q h
  rw [script,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := (mem_lead.mp hi).1
    dsimp;omega
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp (List.mem_filter.mp hi).1
  dsimp;omega

variable {s : State} {a b c d : Int} {t : Nat}

theorem screen_iff :
    screen (bits s a b c d t)=true ↔
      first s a b c d t 23 ∧ watch (bits s a b c d (t+2394))=true := by
  rw [screen,script,List.all_append,List.all_map,List.all_map]
  simp only [Bool.and_eq_true,List.all_eq_true,Function.comp_apply,beq_iff_eq,
    watch,mem_lead,bits,first,and_imp,Nat.add_assoc]

theorem recover_screen (hs : InkRectangle s a b c d)
    (h : screen (bits s a b c d t)=true) :
    Ready s a b c d (t+2394) ∧ Shorter s a b c d (t+2394) := by
  obtain ⟨ha,hb⟩ := screen_iff.mp h
  exact ⟨ha.ready,(recover hs ha.ready).mp hb⟩

theorem standard (proof : Routes) (hs : InkRectangle s a b c d)
    (h : screen (bits s a b c d t)=true) :
    (∀ i, record s a b c d (t+2394+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+2811) 104 v ∧
        StandardHighwayFrom s (t+2820) v := by
  obtain ⟨hw,hh⟩ := recover_screen hs h
  exact ⟨hh.forever proof hs hw.broad,_,drift_ok _,hh.physical proof hs hw.broad⟩

theorem accepts (h : PulseFrom s a b c d t) :
    screen (bits s a b c d (t+92))=true := by
  rw [screen_iff,watch_iff]
  constructor
  · intro i _ hp
    rw [show t+92+2+i=t+(94+i) by omega,h,standardPulse]
    unfold beat at hp;omega
  intro i _ _
  change record s a b c d (t+92+2394+i)=true ↔ beat i
  rw [show t+92+2394+i=t+(2486+i) by omega,h,standardPulse,beat];omega

theorem screen_iff_standard (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, screen (bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨v,hv,_,hh⟩ := (standard proof hs h).2
    exact ⟨_,v,hv,hh⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨U,hu⟩ := signal_of_standard h a b c d
  exact ⟨_, accepts hu⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.length
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bounds
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.screen_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.recover_screen
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.accepts
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.screen_iff_standard
