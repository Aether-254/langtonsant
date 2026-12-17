import CostLedger

/-!
# A two-unit account of the observer's first visible marks
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Cost

/-- Has a mark of absolute departure parity r occurred in [U,t)? -/
def lit (s : State) (p : Box) (U t r : Nat) : Bool :=
  (List.range t).any fun i => decide (U≤i ∧ i%2=r) && bit s p i

def rank (s : State) (p : Box) (U t : Nat) : Nat :=
  tick (lit s p U t 0)+tick (lit s p U t 1)

variable {s : State} {p : Box} {U t r u : Nat}

theorem lit_iff : lit s p U t r=true ↔
    ∃ i<t, U≤i ∧ i%2=r ∧ bit s p i=true := by
  simp only [lit,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem lit_mono (h : t≤u) (e : lit s p U t r=true) : lit s p U u r=true := by
  obtain ⟨i,hi,hg⟩ := lit_iff.mp e
  exact lit_iff.mpr ⟨i,Nat.lt_of_lt_of_le hi h,hg⟩

theorem tick_mono (s : State) (p : Box) (U r : Nat) (h : t≤u) :
    tick (lit s p U t r)≤tick (lit s p U u r) := by
  cases e : lit s p U t r
  · exact Nat.zero_le _
  rw [lit_mono h e];exact Nat.le_refl _

theorem rank_mono (s : State) (p : Box) (U : Nat) (h : t≤u) :
    rank s p U t≤rank s p U u :=
  Nat.add_le_add (tick_mono _ _ _ _ h) (tick_mono _ _ _ _ h)

theorem rank_bound (s : State) (p : Box) (U t : Nat) : rank s p U t≤2 := by
  unfold rank tick
  split <;> split <;> omega

theorem same_lamp (h : t≤u) (g : rank s p U t=rank s p U u)
    (hr : r<2) (e : lit s p U u r=true) : lit s p U t r=true := by
  have h₀ := tick_mono s p U 0 h
  have h₁ := tick_mono s p U 1 h
  have he : tick (lit s p U u r)=1 := by rw [e];rfl
  unfold rank at g
  have hm : tick (lit s p U t r)=1 := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> omega
  cases ht : lit s p U t r
  · rw [ht] at hm;contradiction
  rfl

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.lit_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.lit_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.tick_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.rank_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.rank_bound
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.same_lamp
