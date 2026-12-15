import RibbonSpectrumMeter

/-!
# All starting times and partial periods

No condition on the initial comparison phase. Here A is the
record count in the very window in question, not the full-period
mass. The finite cost includes both incomplete ends.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {s : State} {a b c d : Int} {U P : Nat}

theorem density (hc : SignalCycle s a b c d U P) (hp : 0<P) (t n : Nat) :
    n≤P*(events s a b c d t n).length+(U+P) := by
  have hh : ∀ t≥U, ∀ p, Meter.value ⟨1,0,0⟩ s a b c d t p P≤
      Meter.value ⟨0,P,0⟩ s a b c d t p P := by
    intro u hu p
    simpa [Meter.value] using Nat.le_mul_of_pos_right P (hc.positive hp hu)
  simpa [Meter.value,Meter.weight] using extend _ _ hp hh t 0 n

private theorem window {k : Nat} (hc : SignalCycle s a b c d U P) (hp : 0<P)
    (h : ∀ t≥U, ∀ p, 4*P+4*k*(events s a b c d t P).length≤errors s a b c d t p (P*104))
    (t p n : Nat) : n+k*(events s a b c d t n).length≤
      26*errors s a b c d t p n+(1+k)*(U+P*104) := by
  have hh : ∀ t≥U, ∀ p, Meter.value ⟨1,k,0⟩ s a b c d t p (P*104)≤
      Meter.value ⟨0,0,26⟩ s a b c d t p (P*104) := by
    intro u hu q
    have hx := h u hu q
    simp only [Meter.value,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,hc.count hu,
      Nat.mul_left_comm k 104]
    rw [Nat.mul_assoc 4 k] at hx
    omega
  simpa only [Meter.value,Meter.weight,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    using extend _ _ (Nat.mul_pos hp (by decide : 0<104)) hh t p n

theorem all52 (hc : SignalCycle s a b c d U P) (hd : ¬52∣P) (t p n : Nat) :
    n+13*(events s a b c d t n).length≤26*errors s a b c d t p n+14*(U+P*104) :=
  window (k:=13) hc (Nat.pos_of_ne_zero (fun hq => hd (hq ▸ Nat.dvd_zero 52)))
    (fun _ ht => lower52 hc ht hd) t p n

theorem all13 (hc : SignalCycle s a b c d U P) (hd : ¬13∣P) (t p n : Nat) :
    n+22*(events s a b c d t n).length≤26*errors s a b c d t p n+23*(U+P*104) :=
  window (k:=22) hc (Nat.pos_of_ne_zero (fun hq => hd (hq ▸ Nat.dvd_zero 13)))
    (fun _ ht => lower13 hc ht hd) t p n

theorem all4 (hc : SignalCycle s a b c d U P) (hp : 0<P)
    (hd : Nat.gcd P 104≤4) (t p n : Nat) :
    n+24*(events s a b c d t n).length≤26*errors s a b c d t p n+25*(U+P*104) ∧
    26*errors s a b c d t p n≤n+24*(events s a b c d t n).length+26*(U+P*104) := by
  refine ⟨window (k:=24) hc hp (fun _ ht q => Nat.le_of_eq (exact4 hc ht hd q).symm) t p n,?_⟩
  have hh : ∀ t≥U, ∀ p, Meter.value ⟨0,0,26⟩ s a b c d t p (P*104)≤
      Meter.value ⟨1,24,0⟩ s a b c d t p (P*104) := by
    intro u hu q
    simp only [Meter.value,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,hc.count hu,
      exact4 hc hu hd]
    omega
  simpa [Meter.value,Meter.weight] using
    extend _ _ (Nat.mul_pos hp (by decide : 0<104)) hh t p n

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.density
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.all52
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.all13
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.all4
