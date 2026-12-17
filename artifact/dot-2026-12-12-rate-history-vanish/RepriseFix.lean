import RepriseHarvest

/-!
# Vanishing price and exact fixed-threshold matches
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Noisy Cost

variable {s : State} {w : Nat → Bool} {z : Box}

theorem prefix_match (hu : Uniform w) (h : Vanish s z w) (m : Nat) :
    ∃ t, Reads s z t w m := by
  obtain ⟨L,hL,hr⟩ := hu m
  obtain ⟨n,hn,t,p,he⟩ := h (2*L) (2*L)
  let e := gap p z+errors s p w t n
  have hg : 2*L*e<n := he
  rw [Nat.mul_assoc] at hg
  have hx : L*(e+1)≤n := by rw [Nat.mul_succ];omega
  obtain ⟨b,_,hb⟩ := harvest hr (s:=s) (p:=p) (z:=z) (t:=t) (Nat.le_refl _) hx
  exact ⟨t+b,hb⟩

theorem fixed_iff (hu : Uniform w) : Vanish s z w ↔ Fixed s z w := by
  constructor
  · intro h A n
    obtain ⟨L,_,hr⟩ := hu n
    obtain ⟨t,he⟩ := prefix_match hu h (A+L)
    obtain ⟨b,hb,hg,hx⟩ := hr A
    exact ⟨t+b,by omega,fun i hi => by rw [Nat.add_assoc,he _ (by omega),hx _ hi]⟩
  intro h
  apply vanish_iff.mpr
  intro c N
  obtain ⟨t,_,he⟩ := h 0 (N+1)
  exact ⟨N+1,by omega,t,by rw [exact_free he,Nat.mul_zero];omega⟩

theorem vanish_of_common (hc : Common s w) (z : Box) : Vanish s z w := by
  obtain ⟨p,t,he⟩ := hc
  intro c N
  let n := N+c*gap p z+1
  have hg : Reads s p t w n := fun i _ => he i
  exact ⟨n,by dsimp [n];omega,t,p,by rw [exact_free hg,Nat.add_zero];dsimp [n];omega⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.prefix_match
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.fixed_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.vanish_of_common
