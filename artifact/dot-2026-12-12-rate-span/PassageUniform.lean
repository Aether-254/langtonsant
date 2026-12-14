import PassageRecords

/-!
# A uniform record bound over all subwindows

Count all arrivals at new coordinate extremes. The estimate uses
only the *length* of the chosen window, not its start time. It holds
at every horizon unless a translating block has already been witnessed.
-/
namespace LangtonsAnt.FinitePassage.Span

def InkRectangle (s : State) (a b c d : Int) : Prop :=
  ∀ p : Point, s.board p=true → (a≤p.1 ∧ p.1≤b) ∧ (c≤p.2 ∧ p.2≤d)

theorem both_growth {s : State} {a b c d : Int} {T N : Nat}
    (h : InkRectangle s a b c d) (hn : ¬Witnessed s (T+N)) :
    recordCharge N*(width s a b (T+N)-width s a b T)≤N ∧
    recordCharge N*(heightSpan s c d (T+N)-heightSpan s c d T)≤N := by
  refine ⟨width_growth (fun p hp => (h p hp).1) hn,?_⟩
  apply width_growth (s := rotateState .east s) (fun p hp => ?_) (fun hw => hn hw.pullback)
  exact (h (rotatePoint (inverseRotation .east) p) hp).2

theorem event_bound {s : State} {a b c d : Int} {T N : Nat}
    (h : InkRectangle s a b c d) (hn : ¬Witnessed s (T+N)) :
    recordCharge N*(events s a b c d T N).length≤2*N := by
  obtain ⟨hx,hy⟩ := both_growth h hn
  have he := event_change s a b c d T N
  unfold extent at he
  have hc : (events s a b c d T N).length ≤ width s a b (T+N)-width s a b T+
      (heightSpan s c d (T+N)-heightSpan s c d T) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_add];omega

/-- Violation on any subwindow suffices for a witnessed translating
tail with one whole period completed by the end of that window. -/
theorem event_trigger {s : State} {a b c d : Int} {T N : Nat}
    (h : InkRectangle s a b c d)
    (hf : 2*N<recordCharge N*(events s a b c d T N).length) : Witnessed s (T+N) :=
  Classical.byContradiction (fun hn => Nat.not_le.mpr hf (event_bound h hn))

theorem event_loglog {s : State} {a b c d : Int} {T N : Nat}
    (h : InkRectangle s a b c d) (hn : ¬Witnessed s (T+N)) :
    N.log2.log2*(events s a b c d T N).length≤N := by
  have hm : 2*N.log2.log2≤recordCharge N := Nat.le_max_left _ _
  have he := Nat.le_trans (Nat.mul_le_mul_right _ hm) (event_bound h hn)
  rw [Nat.mul_assoc] at he
  omega

/-- Vanishing upper Banach density, stated without real-valued limits. -/
def Sparse (s : State) (a b c d : Int) : Prop :=
  ∀ k : Nat, ∃ L : Nat, ∀ T N : Nat, L≤N → k*(events s a b c d T N).length<N

theorem sparse_threshold {s : State} {a b c d : Int}
    (h : InkRectangle s a b c d) (hp : ¬PeriodicTail s)
    (k T N : Nat) (hN : 2^(2^(k+1))≤N) : k*(events s a b c d T N).length<N := by
  have hn := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hN
  have ht := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr hN
  have hm := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) ht
  have hk := (Nat.le_log2 (Nat.ne_of_gt hm)).mpr ht
  have he := Nat.le_trans (Nat.mul_le_mul_right _ hk)
    (event_loglog (T := T) (N := N) h (fun hw => hp hw.periodic))
  rw [Nat.succ_mul] at he
  by_cases hz : (events s a b c d T N).length=0
  · simpa [hz] using hn
  omega

theorem sparse {s : State} {a b c d : Int}
    (h : InkRectangle s a b c d) (hp : ¬PeriodicTail s) : Sparse s a b c d :=
  fun k => ⟨_,sparse_threshold h hp k⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.both_growth
#print axioms LangtonsAnt.FinitePassage.Span.event_bound
#print axioms LangtonsAnt.FinitePassage.Span.event_trigger
#print axioms LangtonsAnt.FinitePassage.Span.event_loglog
#print axioms LangtonsAnt.FinitePassage.Span.sparse_threshold
#print axioms LangtonsAnt.FinitePassage.Span.sparse
