import RibbonRawAllowance

/-!
# The 96-probe guarded and 168-probe enclosure-only tests

All physical conclusions require Plans. The grammar-based recovery
and count of observations do not. Offset 451 is the last queried
departure of the compact panel (2325 from the unguarded start).
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

open Paint

def preludeBits := (List.range 18).flatMap fun k => [104*k,104*k+14,104*k+47,104*k+57]
def keys := preludeBits.map (fun i => (2+i,true)) ++ compact.map (fun i => (1874+i,pulse i))
def bare (w : Nat → Bool) := keys.all (fun q => w q.1 == q.2)

theorem keys_count : keys.length=168 := by
  have h : preludeBits.length=72 := by decide +kernel
  rw [keys,List.length_append,List.length_map,List.length_map,h,compact_count.1]

theorem prelude_mem {i : Nat} : i∈preludeBits ↔ i<104*18 ∧ beat i := by
  simp [preludeBits,beat]
  constructor
  · rintro ⟨k,hk,hi⟩
    omega
  intro hi
  exact ⟨i/104,by omega,by omega⟩

theorem keys_bound : ∀ q∈keys, 2≤q.1 ∧ q.1<2326 := by
  intro q h
  rw [keys,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := (prelude_mem.mp hi).1
    dsimp;omega
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := compact_bound hi
  dsimp;omega

variable {s : State} {a b c d : Int} {t : Nat}

theorem bare_iff :
    bare (bits s a b c d t)=true ↔
      first s a b c d t 18 ∧ checkEnd (bits s a b c d (t+1874))=true := by
  rw [bare,keys,List.all_append,List.all_map,List.all_map]
  simp only [Bool.and_eq_true,List.all_eq_true,Function.comp_apply,beq_iff_eq,
    checkEnd,prelude_mem,bits,first,and_imp,Nat.add_assoc]

theorem first.broad (h : first s a b c d t 18) : Broad s a b c d (t+1874) :=
  ⟨by omega,h.gain (by decide)⟩

theorem compact_sound (proof : Plans) (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : checkEnd (bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  have hh := (recover_broad hs hw).mp h
  exact ⟨hh.future proof hs hw,_,drift_ok _,hh.physical proof hs hw⟩

theorem bare_sound (proof : Plans) (hs : InkRectangle s a b c d)
    (h : bare (bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+1874+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+2291) 104 v ∧ StandardHighwayFrom s (t+2300) v :=
  compact_sound proof hs (bare_iff.mp h).1.broad (bare_iff.mp h).2

theorem bare_accepts (h : PulseFrom s a b c d t) :
    bare (bits s a b c d (t+92))=true := by
  rw [bare_iff,checkEnd,List.all_eq_true]
  constructor
  · intro i _ hp
    rw [show t+92+2+i=t+(94+i) by omega,h,standardPulse]
    unfold beat at hp;omega
  intro i _
  rw [beq_iff_eq,Bool.eq_iff_iff,pulse,decide_eq_true_eq,bits]
  rw [show t+92+1874+i=t+(1966+i) by omega,h,standardPulse];omega

theorem bare_iff_standard (proof : Plans) (hs : InkRectangle s a b c d) :
    (∃ t, bare (bits s a b c d t)=true) ↔ ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨v,hv,_,hh⟩ := (bare_sound proof hs h).2
    exact ⟨_,v,hv,hh⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨u,hu⟩ := signal_of_standard h a b c d
  exact ⟨u+92,bare_accepts hu⟩

theorem compact_iff_standard (proof : Plans) (hs : InkRectangle s a b c d) :
    (∃ t, Broad s a b c d t ∧ checkEnd (bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨t,hw,h⟩
    obtain ⟨v,hv,_,hh⟩ := (compact_sound proof hs hw h).2
    exact ⟨_,v,hv,hh⟩
  intro h
  obtain ⟨t,ht⟩ := (bare_iff_standard proof hs).mpr h
  exact ⟨_,(bare_iff.mp ht).1.broad,(bare_iff.mp ht).2⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.keys_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.keys_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.first.broad
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_accepts
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bare_iff_standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.compact_iff_standard
