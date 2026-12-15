import RibbonSpectrumAverage

/-!
# Separating sparse and translating signals

For a fixed seed and ink enclosure the three distinct notions
below all characterize absence of a translating tail. They are
not assertions about raw per-phase rates averaged over seeds.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {s : State} {a b c d : Int} {U P T : Nat} {v : Point}

/-- At arbitrarily large lengths, all three neighboring phases
on a *single* interval are at most a fixed tolerance above 1/26.
The tolerance is then made arbitrarily small. -/
def Loose (s : State) (a b c d : Int) : Prop :=
  ∀ K N, ∃ t p n, N≤n ∧
    ∀ i<3, K*(26*errors s a b c d t (p+i) n)≤K*n+n

/-- The phase sum per tick approaches 4 uniformly in the start.
The lower bound 4 is automatic by the exact average identity. -/
def Mean (s : State) (a b c d : Int) : Prop :=
  ∀ K, ∃ N, ∀ t n, N≤n → K*bill s a b c d t n≤K*(4*n)+n

theorem separated (hc : SignalCycle s a b c d U P) (hd : ¬52∣P) :
    Above s a b c d := by
  have hp : 0<P := Nat.pos_of_ne_zero (fun hq => hd (hq ▸ Nat.dvd_zero 52))
  refine ⟨P,hp,P*(14*(U+P*104))+13*(U+P),?_⟩
  intro t p n hn
  have he := Nat.mul_le_mul_left P (all52 hc hd t p n)
  rw [Nat.mul_add,Nat.mul_add P (26*_),Nat.mul_left_comm P 13] at he
  have := density hc hp t n
  omega

theorem translation_above (h : HighwayFrom s T P v) (hd : ¬52∣P)
    (a b c d : Int) : Above s a b c d := by
  obtain ⟨U,_,hc,_⟩ := event_schedule h a b c d
  exact separated (U:=U) hc hd

theorem triple (hc : SignalCycle s a b c d U P) (hp : 0<P)
    (t p n : Nat) (hn : 26*(U+P)+309*P<n) :
    ∃ i<3, P*n+n<P*(26*errors s a b c d t (p+i) n) := by
  apply Classical.byContradiction
  intro hh
  have h (i : Nat) (hi : i<3) :
      P*(26*errors s a b c d t (p+i) n)≤P*n+n :=
    Nat.le_of_not_lt (fun he => hh ⟨i,hi,he⟩)
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  rw [Nat.add_zero] at h₀
  have hx : 3*n+26*(events s a b c d t n).length≤26*errors s a b c d t p n+
      26*errors s a b c d t (p+1) n+26*errors s a b c d t (p+2) n+309 := by
    have := three s a b c d t p n
    have := marks_bound p n
    have := marks_bound (p+1) n
    have := marks_bound (p+2) n
    omega
  have hy := Nat.mul_le_mul_left P hx
  simp only [Nat.mul_add,Nat.mul_left_comm P 3 n,Nat.mul_comm P 309,
    Nat.mul_left_comm P 26 (events s a b c d t n).length] at hy
  have := density hc hp t n
  omega

theorem loose_iff (hs : InkRectangle s a b c d) :
    Loose s a b c d ↔ ¬PeriodicTail s := by
  constructor
  · intro h ht
    obtain ⟨U,P,hp,hc⟩ := (repeats_iff hs).mpr ht
    obtain ⟨t,p,n,hn,hh⟩ := h P (26*(U+P)+309*P+1)
    obtain ⟨i,hi,he⟩ := triple hc hp t p n hn
    exact Nat.not_le.mpr he (hh i hi)
  intro hn K N
  obtain ⟨L,h⟩ := nontranslation hs hn K
  exact ⟨0,0,N+L,by omega,fun i _ => (h 0 (0+i) (N+L) (by omega)).2⟩

theorem equal_iff (hs : InkRectangle s a b c d) :
    Equal s a b c d ↔ ¬PeriodicTail s := by
  refine ⟨fun h => (loose_iff hs).mp ?_,nontranslation hs⟩
  intro K N
  obtain ⟨L,hh⟩ := h K
  exact ⟨0,0,N+L,by omega,fun i _ => (hh 0 (0+i) (N+L) (by omega)).2⟩

theorem mean_iff (hs : InkRectangle s a b c d) :
    Mean s a b c d ↔ ¬PeriodicTail s := by
  constructor
  · intro h ht
    obtain ⟨U,P,hp,hc⟩ := (repeats_iff hs).mpr ht
    obtain ⟨N,hh⟩ := h P
    let n := N+96*(U+P)+1
    have hx := hh 0 n (by unfold n;omega)
    rw [average,Nat.mul_add,Nat.mul_left_comm P 96] at hx
    have := density hc hp 0 n
    unfold n at *
    omega
  intro hn K
  obtain ⟨N,hh⟩ := sparse hs hn (96*K)
  refine ⟨N,?_⟩
  intro t n hl
  have hx := hh t n hl
  rw [Nat.mul_assoc] at hx
  rw [average,Nat.mul_add,Nat.mul_left_comm K 96]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.separated
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.translation_above
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.triple
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.loose_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.equal_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.mean_iff
