import RibbonSpectrumWindows

/-!
# Uniform convergence to the baseline in the absence of translation

Equal means the normalized Hamming error tends uniformly to
1/26 over all starting ticks and phases. Above requires one fixed
positive gap on the same set of windows. They are disjoint.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

def Equal (s : State) (a b c d : Int) : Prop :=
  ∀ K, ∃ N, ∀ t p n, N≤n →
    K*n≤K*(26*errors s a b c d t p n)+n ∧ K*(26*errors s a b c d t p n)≤K*n+n

def Above (s : State) (a b c d : Int) : Prop :=
  ∃ K>0, ∃ N, ∀ t p n, N≤n → K*n+n≤K*(26*errors s a b c d t p n)

variable {s : State} {a b c d : Int}

theorem baseline (s : State) (a b c d : Int) (t p n : Nat) :
    n≤26*errors s a b c d t p n+26*(events s a b c d t n).length+103 ∧
    26*errors s a b c d t p n≤n+26*(events s a b c d t n).length+103 := by
  have hm := marks_bound p n
  have hh := mass s a b c d t p n
  have hp := partition (record s a b c d) t p n
  rw [show count (record s a b c d) t n=(events s a b c d t n).length by rfl] at hp
  omega

theorem nontranslation (hs : InkRectangle s a b c d) (hn : ¬PeriodicTail s) :
    Equal s a b c d := by
  intro K
  obtain ⟨L,hL⟩ := sparse hs hn (52*K)
  refine ⟨L+206*K,?_⟩
  intro t p n hl
  have he := hL t n (by omega)
  rw [Nat.mul_assoc] at he
  have ha := Nat.mul_le_mul_left K (baseline s a b c d t p n).1
  have hb := Nat.mul_le_mul_left K (baseline s a b c d t p n).2
  rw [Nat.mul_add,Nat.mul_add K _ (26*_),
    Nat.mul_left_comm K 26 (events s a b c d t n).length,Nat.mul_comm K 103] at ha hb
  omega

theorem Equal.not_above (h : Equal s a b c d) : ¬Above s a b c d := by
  rintro ⟨K,_,N,hn⟩
  obtain ⟨L,hl⟩ := h (2*K)
  have he := (hl 0 0 (L+N+1) (by omega)).2
  have hh := hn 0 0 (L+N+1) (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc (2) K (L+N+1)] at he
  omega

theorem Equal.not_below (h : Equal s a b c d) : ¬Below s a b c d := by
  rintro ⟨K,_,hh⟩
  obtain ⟨L,hl⟩ := h (2*K)
  obtain ⟨t,p,n,hn,he⟩ := hh (L+1)
  have hx := (hl t p n (by omega)).1
  rw [Nat.mul_assoc,Nat.mul_assoc 2 K (26*_),Nat.mul_left_comm K 26] at hx
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.baseline
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.nontranslation
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Equal.not_above
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Equal.not_below
