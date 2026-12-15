import RibbonRawCompact

/-!
# Local grammar at span 37

Only the shape of hops longer than 74 is left to the caller.
The two short-hop rules require no such long-gap information.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

open Entry

structure Narrow (f : Nat → Prop) (t l : Nat) (s : State) (a b : Int) : Prop where
  cover : Supported s a b
  wide : 37≤width s a b t
  clock : ∀ i, newColumn s a b (t+i)=true ↔ f i ∧ i%2=l%2

variable {s : State} {a b c d : Int} {t l i j r : Nat} {f : Nat → Prop}

theorem Narrow.pair (h : Narrow f t l s a b) (hh : Hop f i j) (he : i%2=l%2) :
    j-i≤74 → Pair s a b (t+i) (j-i) := by
  intro hs
  have ht := hh.lt
  have hp := hh.span
  have hw := Nat.le_trans h.wide (width_mono s a b (Nat.le_add_right t i))
  refine ⟨by omega,by omega,(h.clock _).mpr ⟨hh.left,he⟩,?_,?_⟩
  · rw [show t+i+(j-i)=t+j by omega,h.clock]
    exact ⟨hh.right,hh.parity.symm.trans he⟩
  intro q hq hq'
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h.clock]
  exact fun h' => hh.clear _ (by omega) (by omega) (h'.2.trans he.symm) h'.1

theorem next_of_narrow (h : Narrow f t l s a b) (ha : Hop f l i) (hb : Hop f i j)
    (ht : 4≤t) (ha' : i-l≤14) : j-i=10 ∨ 30≤j-i := by
  by_cases hr : 30≤j-i
  · exact .inr hr
  have hu := response (h.pair ha rfl (by omega)) h.cover (by omega) ha'
  have hl := ha.lt
  exact hu.1 _ (by rw [show t+l+(i-l)=t+i by omega];exact h.pair hb ha.parity.symm (by omega))

theorem small_or_long (ht : 4≤t) (hs : ∀ l, ∃ s a b, Narrow f t l s a b)
    {F : Nat → Prop} (full : ∀ {i j}, Hop F i j → Hop f i j)
    (large : ∀ {i j}, Hop F i j → 74<j-i → (j-i)%4=2) :
    Grammar F := by
  constructor
  · intro l r h
    by_cases hL : 74<r-l
    · exact ⟨by omega,large h hL⟩
    obtain ⟨s,a,b,hh⟩ := hs l
    exact size (hh.pair (full h) rfl (by omega)) hh.cover
  · intro l i j ha hb hh
    obtain ⟨s,a,b,h⟩ := hs l
    exact next_of_narrow h (full ha) (full hb) ht hh
  intro l i j r ha hb hc ha' hb'
  obtain ⟨s,a,b,h⟩ := hs l
  obtain ⟨s',a',b',h'⟩ := hs i
  have hu := next_of_narrow h (full ha) (full hb) ht ha'
  have hv := next_of_narrow h' (full hb) (full hc) ht hb'
  have hli := ha.lt
  have hij := hb.lt
  have hji : j-i=10 := by omega
  rcases hv with hr|hr
  · have hb'' := h.pair (full hb) ha.parity.symm (by omega)
    have hc'' := h.pair (full hc) (ha.parity.trans hb.parity).symm (by omega)
    rw [hji] at hb''
    rw [hr] at hc''
    have hh := (response (h.pair (full ha) rfl (by omega)) h.cover (by omega) ha').2
    rw [show t+l+(i-l)=t+i by omega,show 20=10+10 by decide,
      reads_append,←run_add,show t+i+1+10=t+j+1 by omega,ten_reads hb'' h.cover,
      ten_reads hc'' h.cover] at hh
    contradiction
  omega

private theorem aligned_narrow (s : State) (t l i : Nat) :
    arrivalX s (t+i)=arrivalX s (t+l) ↔ i%2=l%2 := by
  rw [arrival_shift,arrival_shift]
  cases he : arrivalX s t <;> split <;> split <;> simp <;> omega

theorem narrow (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ l, ∃ s' a' b', Narrow (recorded s a b c d t) t l s' a' b' := by
  intro l
  cases he : arrivalX s (t+l)
  · refine ⟨rotateState .east s,c,d,
      fun p hb => (hs (rotatePoint (inverseRotation .east) p) hb).2,hw.2.2,?_⟩
    intro i
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,Bool.not_eq_true',
      ←aligned_narrow s t l i,he]
  refine ⟨s,a,b,fun p hb => (hs p hb).1,hw.2.1,?_⟩
  intro i
  rw [(record_axes s a b c d _).1,Bool.and_eq_true,←aligned_narrow s t l i,he]


def localBits (f : Nat → Prop) (u i : Nat) := f i ∧ u≤i ∧ i≤u+24

theorem local_grammar {c d : Int} (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (u : Nat) :
    Grammar (localBits (recorded s a b c d t) u) := by
  apply small_or_long hw.1 (narrow hs hw)
  · intro i j h
    refine ⟨h.lt,h.span,h.parity,h.left.1,h.right.1,?_⟩
    intro k hi hj hp hh
    exact h.clear k hi hj hp ⟨hh,Nat.le_trans h.left.2.1 (Nat.le_of_lt hi),
      Nat.le_trans (Nat.le_of_lt hj) h.right.2.2⟩
  intro i j h hh
  have := h.left.2
  have := h.right.2
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Narrow.pair
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.next_of_narrow
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.small_or_long
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.narrow
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.local_grammar
