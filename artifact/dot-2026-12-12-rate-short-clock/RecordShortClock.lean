import RecordAxisRates
import PulseVerified

/-!
# Short record periods and the uniform pause

The previously certified 21-departure pause excludes a 21-cycle.
The separate 42-tick charge on each axis excludes 22 and all other
short even periods. Only an odd shift can give a period below 42,
and it must be a single alternating train.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U q t : Nat}

theorem SignalCycle.twenty_one (h : SignalCycle s a b c d U q)
    (hl : InkRectangle s a b c d) (ht : U≤t) :
    q≤254*quietCount s a b c d t 21 q :=
  h.quiet_rate ht (C:=50195) (quiet_twenty_one_count hl t)

theorem SignalCycle.even_lower (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) (he : q%2=0) :
    42≤q ∧ (q%4=0 → 84≤q) := by
  have hm := h.positive hq (Nat.le_refl U)
  rw [record_rises] at hm
  obtain ⟨⟨hi,hx⟩,⟨hj,hy⟩⟩ := h.even_price hs he (Nat.le_refl U)
  omega

theorem SignalCycle.minimum23 (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) : 23≤q := by
  have hh := h.lower hs hq
  by_cases he : q%2=0
  · have := h.even_lower hs hq he;omega
  obtain ⟨j,_,hj⟩ := quiet_twenty_one hs U
  have hv := h.positive hq (Nat.le_add_right U j)
  by_cases hq' : q=21
  · rw [hq',hj] at hv;contradiction
  omega

theorem SignalCycle.one (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63) (ht : U≤t) :
    (events s a b c d t q).length=1 := by
  have := h.bound hs ht
  have := h.odd_count hs ho ht
  omega

theorem SignalCycle.singleton (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63) (ht : U≤t)
    (he : record s a b c d t=true) : events s a b c d t q=[0] := by
  have hh : 0∈events s a b c d t q :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),he⟩
  have hm := h.one hs ho hi ht
  cases hv : events s a b c d t q with
  | nil => rw [hv] at hh;contradiction
  | cons i l =>
    rw [hv,List.length_cons] at hm
    have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
    rw [hv,hl,List.mem_singleton] at hh
    rw [hl,hh]

theorem SignalCycle.train (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63) (ht : U≤t)
    (he : record s a b c d t=true) (i : Nat) :
    record s a b c d (t+i)=true ↔ i%q=0 := by
  have hx := h.iterate (T:=t+i%q) (by omega) (i/q)
  rw [Nat.add_assoc,Nat.mod_add_div] at hx
  rw [hx]
  constructor
  · intro hh
    have hm : i%q∈events s a b c d t q :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)),hh⟩
    rwa [h.singleton hs ho hi ht he,List.mem_singleton] at hm
  intro hh
  rwa [hh,Nat.add_zero]

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.twenty_one
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.even_lower
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.minimum23
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.one
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.singleton
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.train
