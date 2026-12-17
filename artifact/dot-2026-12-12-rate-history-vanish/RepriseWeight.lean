import RepriseFull

/-!
# Positive weighted prices: sparse samples collapse to zero-cost witnesses
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Noisy Cost

def Cheap (s : State) (z : Box) (a : Weights) (w : Nat → Bool) :=
  ∀ c N, ∃ n≥N, ∃ t p, c*price a s z p w t n<n

variable {s : State} {z : Box} {w : Nat → Bool} {a : Weights} {q : Nat}

theorem Cheap.vanish (h : Cheap s z a w) (hp : 0<a.pad) (he : 0<a.err) :
    Vanish s z w := by
  intro c N
  obtain ⟨n,hn,t,p,hg⟩ := h c N
  exact ⟨n,hn,t,p,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c
    (Nat.add_le_add (Nat.le_mul_of_pos_left _ hp) (Nat.le_mul_of_pos_left _ he))) hg⟩

theorem exact_zero (h : Fixed s z w) (a : Weights) (A n : Nat) :
    ∃ t≥A, Reads s z t w n ∧ price a s z z w t n=0 := by
  obtain ⟨t,ht,hm⟩ := h A n
  exact ⟨t,ht,hm,by rw [price,(gap_zero z z).mpr rfl,exact_free hm];simp⟩

theorem zero_rate (h : Fixed s z w) (a : Weights) (q : Nat) :
    Budget s z a w q 0 := by
  refine ⟨0,fun k => ?_⟩
  obtain ⟨t,_,_,he⟩ := exact_zero h a 0 (q*k)
  exact ⟨t,z,by rw [he];omega⟩

theorem cheap_of_zero (h : Budget s z a w q 0) (hq : 0<q) : Cheap s z a w := by
  obtain ⟨K,hK⟩ := h
  intro c N
  let k := N+c*K+1
  have hk : k=N+c*K+1 := rfl
  have hl := Nat.le_mul_of_pos_left k hq
  obtain ⟨t,p,g⟩ := hK k
  rw [Nat.mul_zero,Nat.zero_add] at g
  have he := Nat.mul_le_mul_left c g
  exact ⟨q*k,by omega,t,p,by omega⟩

theorem cheap_iff (hu : Uniform w) (hp : 0<a.pad) (he : 0<a.err) :
    Cheap s z a w ↔ Fixed s z w :=
  ⟨fun h => (fixed_iff hu).mp (h.vanish hp he),
    fun h => cheap_of_zero (zero_rate h a 1) (by decide)⟩

theorem budget_zero_iff (hu : Uniform w) (hp : 0<a.pad) (he : 0<a.err) (hq : 0<q) :
    Budget s z a w q 0 ↔ Cheap s z a w :=
  ⟨fun h => cheap_of_zero h hq,fun g => zero_rate ((cheap_iff hu hp he).mp g) a q⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Cheap.vanish
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.exact_zero
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.zero_rate
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.cheap_of_zero
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.cheap_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.budget_zero_iff
