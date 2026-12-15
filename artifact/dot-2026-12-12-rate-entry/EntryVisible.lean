import EntryFiltered

/-!
# An aligned read constraint from untagged record data

The two consecutive same-axis pairs at phases 37→47 and 94→108
have positive unit signed transverse displacements. Each y displacement
here is measured to the left in the arrival frame, not in fixed compass
coordinates. The first pair determines 14 reads. The second allows at
most three 18-read pieces.
-/
namespace LangtonsAnt.FinitePassage.Span
open Entry

variable {s : State} {a b c d : Int} {U : Nat}

theorem Entry.even_pattern (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence true i)
    (hw : 7≤width s a b U) (hs : Supported s a b) : Pattern (run s (U+95)) 14 := by
  apply (even_pair h hw).pattern hs (.inr rfl)
  intro i hi
  apply Bool.eq_false_iff.mpr
  rw [Ne,show U+94+1+14+i=U+(109+i) by omega,h]
  simp only [sequence,ite_true]
  omega

theorem Entry.odd_pattern (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence false i)
    (hw : 5≤width s a b U) (hs : Supported s a b) : Pattern (run s (U+38)) 10 := by
  apply (odd_pair h hw).pattern hs (.inl rfl)
  intro i hi
  apply Bool.eq_false_iff.mpr
  rw [Ne,show U+37+1+10+i=U+(48+i) by omega,h]
  simp only [sequence,Bool.false_eq_true,ite_false]
  omega

theorem PulseFrom.patterns (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) :
    Pattern (run s (U+104*k+38)) 10 ∧ Pattern (run s (U+104*k+95)) 14 := by
  obtain ⟨hx,hy⟩ := h.span_after k
  have hx' : Supported s a b := fun p hp => (hi p hp).1
  have hy' : Supported (rotateState .east s) c d :=
    fun p hp => (hi (rotatePoint (inverseRotation .east) p) hp).2
  have h' := (h.later k).sequences
  cases e : arrivalX s (U+104*k) <;> simp only [e,Bool.not_true,Bool.not_false] at h'
  · have hf := even_pattern (fun i => (h' i).2) (by omega) hy'
    rw [rotate_run,rotated] at hf
    exact ⟨odd_pattern (fun i => (h' i).1) (by omega) hx',hf⟩
  have ht := odd_pattern (fun i => (h' i).2) (by omega) hy'
  rw [rotate_run,rotated] at ht
  exact ⟨ht,even_pattern (fun i => (h' i).1) (by omega) hx'⟩

namespace Entry

theorem reads_append (s : State) (n m : Nat) :
    reads s (n+m)=reads s n++reads (run s n) m := by
  simp only [reads,List.range_add,List.map_append,List.map_map,Function.comp_def]
  congr 2
  funext i
  unfold readColor
  rw [run_add]

def choices := [usualFourteen,letters "RRLRRLRRLRRLLR",letters "RRLLRRRRLLRRLR"]

theorem Pattern.ten (h : Pattern s 10) :
    arrival s 10=(uniqueTen,1) ∧ reads s 14=uniqueTen++suffix := by
  have hh : arrival s 10=(uniqueTen,1) := List.mem_singleton.mp h.1
  refine ⟨hh,?_⟩
  have hu : reads s 10=uniqueTen := congrArg Prod.fst hh
  rw [show 14=10+4 from rfl,reads_append,hu,h.2]

theorem Pattern.fourteen (h : Pattern s 14) :
    side s.dir s.pos (run s 14).pos=1 ∧ reads s 18 ∈ choices.map (· ++ suffix) := by
  have hh : arrival s 14∈permitted := h.1
  simp only [permitted,arrival,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rw [show 18=14+4 from rfl,reads_append,h.2]
  rcases hh with ⟨he,hp⟩|⟨he,hp⟩|⟨he,hp⟩ <;> exact ⟨hp,by simp [choices,he]⟩

end Entry
end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.patterns
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pattern.ten
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pattern.fourteen
