import RecordSignal

/-!
# Complete zero gaps in every suffix of a nontranslating record word

The all-zero intervals supplied by uniform sparsity can be extended
to gaps flanked on both sides by records. The left endpoint can be
required to lie arbitrarily late.
-/
namespace LangtonsAnt.FinitePassage.Span
open EastExcursionReplay

variable {s : State} {a b c d : Int}

/-- A record, k consecutive zeros, then another record. -/
structure ExactGap (s : State) (a b c d : Int) (t k : Nat) : Prop where
  left : record s a b c d t=true
  silent : ∀ i<k, record s a b c d (t+1+i)=false
  right : record s a b c d (t+1+k)=true

theorem zero_then_record (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T n : Nat) :
    ∃ u≥T, (∀ i<n, record s a b c d (u+i)=false) ∧ record s a b c d (u+n)=true := by
  obtain ⟨u,hu,hz⟩ : ∃ u≥T, events s a b c d u n=[] := by
    by_cases h0 : n=0
    · exact ⟨T,Nat.le_refl _,by simp [h0,events]⟩
    obtain ⟨j,_,he⟩ := quiet_block h T n (by omega) (fun hw => hn hw.periodic)
    exact ⟨_,by omega,he⟩
  obtain ⟨r,hr,hf⟩ := later_record s a b c d u
  obtain ⟨k,_,he,hl⟩ := least_witness (fun k => record s a b c d (u+k)=true)
    (r-u) (by rw [Nat.add_sub_of_le hr];exact hf)
  have hk : n≤k := by
    by_cases hp : k<n
    · rw [empty_iff.mp hz k hp] at he;contradiction
    omega
  refine ⟨u+(k-n),by omega,?_,?_⟩
  · intro i hi
    rw [Nat.add_assoc]
    exact Bool.eq_false_iff.mpr (hl _ (by omega))
  · rw [show u+(k-n)+n=u+k by omega]
    exact he

theorem long_gap (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T n : Nat) :
    ∃ t≥T, ∃ k≥n, ExactGap s a b c d t k := by
  obtain ⟨r,hr,hl⟩ := later_record s a b c d T
  obtain ⟨u,hu,hz,he⟩ := zero_then_record h hn (r+1) n
  obtain ⟨i,hi,ha,hb⟩ := least_witness (fun j => record s a b c d (u-1-j)=true)
    (u-1-r) (by rw [show u-1-(u-1-r)=r by omega];exact hl)
  refine ⟨u-1-i,by omega,i+n,by omega,ha,?_,?_⟩
  · intro j hj
    by_cases hp : j<i
    · rw [show u-1-i+1+j=u-1-(i-1-j) by omega]
      exact Bool.eq_false_iff.mpr (hb _ (by omega))
    rw [show u-1-i+1+j=u+(j-i) by omega]
    exact hz _ (by omega)
  · rw [show u-1-i+1+(i+n)=u+n by omega]
    exact he

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.zero_then_record
#print axioms LangtonsAnt.FinitePassage.Span.long_gap
