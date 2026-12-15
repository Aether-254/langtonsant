import RibbonGainFinite

/-!
# A uniform improvement over the all-zero Hamming baseline

For one fixed K>0, require a gain of at least n/K at arbitrarily
large lengths n. Both comparison phase and starting time may vary.
A merely positive gain with vanishing rate is not this assumption.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

def Uniform (s : State) (a b c d : Int) : Prop :=
  ∃ K>0, ∀ N, ∃ t p n, N≤n ∧ n+K*errors s a b c d t p n≤K*marks p n

variable {s : State} {a b c d : Int} {t p n K L U P : Nat}

theorem finite_margin (hs : InkRectangle s a b c d) (hl : 0<L)
    (hd : 4*K≤recordCharge L) (hn : 8*(K*L)<n)
    (h : n+K*errors s a b c d t p n≤K*marks p n) : Found s t n L := by
  apply finite (D:=2*K) (p:=p) hs hl (by omega)
  simp only [Nat.mul_assoc]
  omega

theorem Uniform.found (h : Uniform s a b c d) (hs : InkRectangle s a b c d) :
    ∃ t n L, Found s t n L := by
  obtain ⟨K,_,hh⟩ := h
  obtain ⟨L,hl,hd⟩ := scale_exists (2*K)
  obtain ⟨t,p,n,hn,he⟩ := hh (8*(K*L)+1)
  exact ⟨t,n,L,finite_margin hs hl (K:=K) (by omega) hn he⟩

theorem Uniform.physical (h : Uniform s a b c d) (hs : InkRectangle s a b c d) :
    PeriodicTail s ∧ ∀ u P v, HighwayFrom s u P v → 104∣P := by
  obtain ⟨_,_,_,he,u,P,v,_,hp,_,_,_,hh,_⟩ := h.found hs
  exact ⟨⟨u,P,v,hp,hh⟩,he⟩

theorem cycle_bound (hc : SignalCycle s a b c d U P) (hne : ¬104∣P)
    (t p n : Nat) : marks p n≤errors s a b c d t p n+U+3*P := by
  by_cases hn : U≤n
  · obtain ⟨Q,hq,⟨k,rfl⟩,ha⟩ := apart_shift hne
    have hh (i : Nat) (hi : record s a b c d (t+U+i)=true) :
        record s a b c d (t+U+i+P*k)=true := (hc.iterate (by omega) k).trans hi
    have hx := shifted hh ha (p+U) (n-U)
    have hm : marks p U≤U := count_le pulse p U
    rw [show n=U+(n-U) by omega,marks_add,errors_add]
    omega
  have hm : marks p n≤n := count_le pulse p n
  omega

theorem Uniform.signal (h : Uniform s a b c d) (hc : SignalCycle s a b c d U P) :
    104∣P := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨K,_,hh⟩ := h
  obtain ⟨t,p,n,hl,he⟩ := hh (K*U+K*(3*P)+1)
  have hx := Nat.mul_le_mul_left K (cycle_bound hc hn t p n)
  rw [Nat.mul_add,Nat.mul_add K] at hx
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.finite_margin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Uniform.found
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Uniform.physical
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.cycle_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Uniform.signal
