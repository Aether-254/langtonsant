import NoisyLamp

/-!
# A visible marked side can never be suppressed later on the same parity
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Fit

variable {s : State} {p : Box} {U P i j t n : Nat}

theorem latched (h : Locked s (anchor s) U P)
    (hi : U≤i) (hg : i<j) (he : i%2=j%2)
    (hb : bit s p i=true) (hk : bit s (anchor s) j=true) : bit s p j=true := by
  have hc : Covers (fronts s p 0) (anchor s) := Grid.has_head s p 0
  have hm := ((keep s hc i).mp ((head_clamp _ _ _).trans hb))
  have hx : (side s i).horizontal=(side s j).horizontal := by
    simpa only [Nat.zero_add] using (axis s 0 i j).mpr he
  have hd := h.same i hi j (by omega) hm.1 hk hx
  have hv := (ordered hm.1 hk hd).mpr hg
  rw [←head_clamp s p,keep s hc]
  rw [hd] at hm
  exact ⟨hk,Int.lt_trans hm.2 hv⟩

/-- Mask the *entire* future head-only signal according to just the
parities seen strictly before t, leaving the gate fixed forever. -/
def frozen (s : State) (p : Box) (U t i : Nat) : Bool :=
  bit s (anchor s) (t+i) && lit s p U t ((t+i)%2)

theorem stable_reads (h : Locked s (anchor s) U P) (ht : U≤t)
    (he : rank s p U t=rank s p U (t+n)) :
    Reads s p t (frozen s p U t) n := by
  intro i hi
  rw [Bool.eq_iff_iff,frozen,Bool.and_eq_true]
  constructor
  · intro hb
    refine ⟨anchor_mark hb,same_lamp (by omega) he (by omega) ?_⟩
    exact lit_iff.mpr ⟨t+i,by omega,by omega,rfl,hb⟩
  rintro ⟨hk,hg⟩
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := lit_iff.mp hg
  exact latched h h₁ (by omega) h₂ h₃ hk

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.latched
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.stable_reads
