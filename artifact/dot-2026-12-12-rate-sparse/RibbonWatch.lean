import RibbonSparse

/-!
# Fixed sparse observer for historical-enclosure expansion

The Bool observer takes only an untagged bit oracle, queried at most
112 times. Its reconstruction of the full 464-tick sample is independent
of Routes. The highway and future-signal conclusions use Routes.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Paint

def watch (bits : Nat → Bool) : Bool :=
  probes.all (fun i => bits i == pulse i)

def bits (s : State) (a b c d : Int) (t i : Nat) : Bool := record s a b c d (t+i)

theorem watch_iff (w : Nat → Bool) :
    watch w=true ↔ Match (fun i => w i=true) := by
  simp only [watch,List.all_eq_true,probes,List.mem_filter,List.mem_range,
    beq_iff_eq,Match,and_imp]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [Bool.eq_iff_iff,pulse,decide_eq_true_eq,beat]

variable {s : State} {a b c d : Int} {t : Nat}

theorem Ready.broad (hw : Ready s a b c d t) : Broad s a b c d t :=
  ⟨hw.1,Nat.le_trans (by decide : 37≤47) hw.2.1,Nat.le_trans (by decide : 37≤47) hw.2.2⟩

theorem recover (hs : InkRectangle s a b c d) (hw : Ready s a b c d t) :
    watch (bits s a b c d t)=true ↔ Shorter s a b c d t := by
  rw [watch_iff]
  exact ⟨fun h => h.decode (grammar hs hw),fun h i hi _ => h i hi⟩

theorem physical (proof : Routes) (hs : InkRectangle s a b c d) (hw : Ready s a b c d t)
    (h : watch (bits s a b c d t)=true) :
    let v := drift (run s (t+417)).dir
    HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  ((recover hs hw).mp h).physical proof hs hw.broad

theorem forever (proof : Routes) (hs : InkRectangle s a b c d) (hw : Ready s a b c d t)
    (h : watch (bits s a b c d t)=true) :
    ∀ i, record s a b c d (t+i)=true ↔ beat i :=
  ((recover hs hw).mp h).forever proof hs hw.broad

theorem late (h : StandardSignal s a b c d) (N : Nat) :
    ∃ t≥N, Ready s a b c d t ∧ watch (bits s a b c d t)=true := by
  obtain ⟨U,h⟩ := h
  let k := N+24
  let u := U+104*k
  have he : N≤u+94 := by unfold u k;omega
  obtain ⟨hx,hy⟩ := h.span_after k
  have hu : U+104*k≤u+94 := by unfold u;omega
  have hw : 47≤2*k := by unfold k;omega
  refine ⟨u+94,he,⟨by omega,Nat.le_trans hw (Nat.le_trans hx (width_mono _ _ _ hu)),
    Nat.le_trans hw (Nat.le_trans hy (width_mono _ _ _ hu))⟩,?_⟩
  rw [watch_iff]
  exact fun i hi _ => sample_of_pulse (h.later k) i (by omega)

theorem iff_standard (proof : Routes) (hs : InkRectangle s a b c d) :
    (∃ t, Ready s a b c d t ∧ watch (bits s a b c d t)=true) ↔
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,hw,h⟩
    exact ⟨_,_,drift_ok _,(physical proof hs hw h).2⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨t,_,ht⟩ := late (signal_of_standard h a b c d) 0
  exact ⟨t,ht⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.watch_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.recover
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.physical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.late
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.iff_standard
