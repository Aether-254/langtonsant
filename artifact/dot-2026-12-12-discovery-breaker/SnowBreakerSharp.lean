import SnowBreakerHalf
import SnowShoalContact

/-!
# Uniform sharp offset and translating orbits
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
open Ink Survey Shoal Growth

variable {s : State} {v : Point} {B K P T C M : Nat}

theorem sharp :
    (∀ (s : State) T n, FiniteSupport s.board → M≤T → 3≤T → Clean s T →
      2*gain s T n≤n+C) ↔ 4≤C := by
  constructor
  · intro h
    obtain ⟨f,T,_,_,ht,hc,hv⟩ := cofinal (max M 3)
    have := h _ T 8 f.finiteSupport (by omega) (by omega) hc
    omega
  intro hc s T n _ _ ht h
  have := half ht h n
  omega

theorem translating (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hf : FiniteSupport s.board) :
    2*gain s (T+P*K) P≤P := by
  obtain ⟨M,hm⟩ := eventual hf
  have ht := hm (max M (T+P*K)) (Nat.le_max_left _ _) (P*5)
  unfold gain at ht
  rw [temporal_blocks hp h hb g (Nat.le_max_right _ _) 5] at ht
  omega

#print axioms sharp
#print axioms translating
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
