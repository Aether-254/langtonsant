import RibbonResponse

/-!
# Untagged record-gap grammar on both axes

Hop f l r connects two successive true bits of the same time
parity, with gap at most 94. No requirement is made on the other
parity. All three grammar rules use the actual initial enclosure,
not a fictitious fresh board at the observation time.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry

structure Hop (f : Nat → Prop) (l r : Nat) : Prop where
  lt : l<r
  span : r-l≤94
  parity : l%2=r%2
  left : f l
  right : f r
  clear : ∀ i, l<i → i<r → i%2=l%2 → ¬f i

structure Grammar (f : Nat → Prop) : Prop where
  shape : ∀ {l r}, Hop f l r → 6≤r-l ∧ (r-l)%4=2
  next : ∀ {l j r}, Hop f l j → Hop f j r → j-l≤14 → r-j=10 ∨ 30≤r-j
  triple : ∀ {l i j r}, Hop f l i → Hop f i j → Hop f j r →
    i-l≤14 → j-i≤14 → 14<r-j

def Ready (s : State) (a b c d : Int) (t : Nat) : Prop :=
  4≤t ∧ 47≤width s a b t ∧ 47≤width (rotateState .east s) c d t

abbrev recorded (s : State) (a b c d : Int) (t i : Nat) :=
  record s a b c d (t+i)=true

structure Side (f : Nat → Prop) (t l : Nat) (s : State) (a b : Int) : Prop where
  cover : Supported s a b
  wide : 47≤width s a b t
  clock : ∀ i, newColumn s a b (t+i)=true ↔ f i ∧ i%2=l%2

variable {s : State} {a b c d : Int} {t l i j r : Nat} {f : Nat → Prop}

theorem Side.pair (h : Side f t l s a b) (hh : Hop f i j) (he : i%2=l%2) :
    Pair s a b (t+i) (j-i) := by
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

theorem next_of_side (h : Side f t l s a b) (ha : Hop f l i) (hb : Hop f i j)
    (ht : 4≤t) (ha' : i-l≤14) : j-i=10 ∨ 30≤j-i := by
  have hu := response (h.pair ha rfl) h.cover (by omega) ha'
  have hl := ha.lt
  exact hu.1 _ (by rw [show t+l+(i-l)=t+i by omega];exact h.pair hb ha.parity.symm)

theorem grammar_of_sides (ht : 4≤t) (hs : ∀ l, ∃ s a b, Side f t l s a b) :
    Grammar f := by
  constructor
  · intro l r h
    obtain ⟨s,a,b,hh⟩ := hs l
    exact size (hh.pair h rfl) hh.cover
  · intro l i j ha hb hh
    obtain ⟨s,a,b,h⟩ := hs l
    exact next_of_side h ha hb ht hh
  intro l i j r ha hb hc ha' hb'
  obtain ⟨s,a,b,h⟩ := hs l
  obtain ⟨s',a',b',h'⟩ := hs i
  have hu := next_of_side h ha hb ht ha'
  have hv := next_of_side h' hb hc ht hb'
  have hli := ha.lt
  have hij := hb.lt
  have hji : j-i=10 := by omega
  rcases hv with hr|hr
  · have hb'' := h.pair hb ha.parity.symm
    have hc'' := h.pair hc (ha.parity.trans hb.parity).symm
    rw [hji] at hb''
    rw [hr] at hc''
    have hh := (response (h.pair ha rfl) h.cover (by omega) ha').2
    rw [show t+l+(i-l)=t+i by omega,show 20=10+10 by decide,
      reads_append,←run_add,show t+i+1+10=t+j+1 by omega,ten_reads hb'' h.cover,
      ten_reads hc'' h.cover] at hh
    contradiction
  omega

private theorem aligned (s : State) (t l i : Nat) :
    arrivalX s (t+i)=arrivalX s (t+l) ↔ i%2=l%2 := by
  rw [arrival_shift,arrival_shift]
  cases he : arrivalX s t <;> split <;> split <;> simp <;> omega

theorem grammar (hs : InkRectangle s a b c d) (hw : Ready s a b c d t) :
    Grammar (recorded s a b c d t) := by
  apply grammar_of_sides hw.1
  intro l
  cases he : arrivalX s (t+l)
  · refine ⟨rotateState .east s,c,d,
      fun p hb => (hs (rotatePoint (inverseRotation .east) p) hb).2,hw.2.2,?_⟩
    intro i
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,Bool.not_eq_true',
      ←aligned s t l i,he]
  refine ⟨s,a,b,fun p hb => (hs p hb).1,hw.2.1,?_⟩
  intro i
  rw [(record_axes s a b c d _).1,Bool.and_eq_true,←aligned s t l i,he]

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Side.pair
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.next_of_side
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.grammar_of_sides
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.grammar
