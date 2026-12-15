import RibbonLensGap

/-!
# Recovering a physical record panel from its first 100 phase scores

The candidate may be any binary word, not necessarily from an ant.
Only the reference trajectory needs ink coverage. These are full
Hamming counts, not individual probes of a sparse set of ticks.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def panel (s : State) (a b c d : Int) (t i : Nat) := record s a b c d (t+i)

variable {s : State} {a b c d : Int} {t n : Nat}

theorem panel_cost (s : State) (a b c d : Int) (t n p : Nat) :
    cost (panel s a b c d t) n p=errors s a b c d t p n := by
  simp only [cost,panel,count,errors,Nat.zero_add]

theorem panel_holes (hs : InkRectangle s a b c d) (t : Nat) (hn : n≤104) :
    Holes (hist (panel s a b c d t) n) := by
  intro r hr
  obtain ⟨i,hi,he⟩ := missing hs (t+r)
  refine ⟨i,?_⟩
  rw [hist_short _ hn (by omega : r+4*i<104)]
  simp [panel,←Nat.add_assoc,he]

theorem panel_eq (hs : InkRectangle s a b c d) (hn : n≤104) (g : Nat → Bool)
    (he : ∀ p<100, errors s a b c d t p n=cost g n p) :
    ∀ i<n, record s a b c d (t+i)=g i :=
  recover hn (panel_holes hs t hn)
    (fun p hp => (panel_cost s a b c d t n p).trans (he p hp))

theorem panel_iff (hs : InkRectangle s a b c d) (hn : n≤104)
    (u : State) (e f g h : Int) (z : Nat) :
    (∀ p<100, errors s a b c d t p n=errors u e f g h z p n) ↔
    ∀ i<n, record s a b c d (t+i)=record u e f g h (z+i) := by
  constructor
  · intro he
    exact panel_eq hs hn (panel u e f g h z)
      (fun p hp => (he p hp).trans (panel_cost u e f g h z n p).symm)
  intro hx p _
  unfold errors
  congr 1
  apply List.filter_congr
  intro i hi
  rw [hx i (List.mem_range.mp hi)]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.panel_cost
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.panel_holes
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.panel_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.panel_iff
