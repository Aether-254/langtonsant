import PassageMargin

/-!
# Aligned pauses and the count of *all* quiet starts

A pause means that the historical enclosure is unchanged, not that
the ant stops or retraces a path. The onset may be any step index,
and the initial ink rectangle is kept fixed across the whole run.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int}

theorem empty_iff {T B : Nat} :
    events s a b c d T B=[] ↔ ∀ j<B, record s a b c d (T+j)=false := by
  constructor
  · intro he j hj
    exact Bool.eq_false_iff.mpr (fun h => by
      have hm : j∈events s a b c d T B :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hj,h⟩
      rw [he] at hm;simp at hm)
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hm
    obtain ⟨hj,hr⟩ := List.mem_filter.mp hm
    rw [h j (List.mem_range.mp hj)] at hr
    contradiction

theorem aligned_quiet (h : InkRectangle s a b c d) {T B M : Nat}
    (hc : B*M+615<21*M+margin s a b c d T) :
    ∃ j<M, events s a b c d (T+B*j) B=[] := by
  apply Classical.byContradiction
  intro he
  have hb : ∀ j<M, 0<(events s a b c d (T+B*j) B).length :=
    fun j hj => List.length_pos_iff.mpr (fun hz => he ⟨j,hj,hz⟩)
  have hm := blocks_count hb
  have hu := twenty_one_events h T (B*M)
  omega

/-- A 20-step record-free block inside any 12,320-step window. -/
theorem quiet_twenty (h : InkRectangle s a b c d) (T : Nat) :
    ∃ j<616, events s a b c d (T+20*j) 20=[] :=
  aligned_quiet h (by omega)

/-- The same guarantee inside 6,440 steps if the two spans are large. -/
theorem quiet_twenty_wide (h : InkRectangle s a b c d) {T : Nat}
    (hx : 147≤width s a b T) (hy : 147≤heightSpan s c d T) :
    ∃ j<322, events s a b c d (T+20*j) 20=[] :=
  aligned_quiet h (by unfold margin;omega)

/-- Number of record-free blocks of length B among the N candidate
starts T,…,T+N−1. Blocks are allowed to overlap. -/
def quietCount (s : State) (a b c d : Int) (T B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => quietCount s a b c d T B n + if events s a b c d (T+n) B=[] then 1 else 0

private theorem shift (s : State) (a b c d : Int) (T B N : Nat) :
    quietCount s a b c d (T+1) B N ≤
      quietCount s a b c d T (B+1) N+(events s a b c d T N).length := by
  induction N with
  | zero => simp [quietCount]
  | succ n ih =>
    have hc := event_change s a b c d T (n+1)
    rw [←Nat.add_assoc,extent_step,event_change] at hc
    rw [quietCount,quietCount,show T+1+n=T+n+1 by omega]
    split
    · next he =>
      by_cases hh : record s a b c d (T+n)=true
      · rw [ite_eq_left hh] at hc;omega
      have h0 : events s a b c d (T+n) (B+1)=[] := by
        apply empty_iff.mpr
        rintro (_|j) hj
        · exact Bool.eq_false_iff.mpr hh
        rw [show T+n+(j+1)=T+n+1+j by omega]
        exact empty_iff.mp he j (by omega)
      rw [ite_eq_left h0]
      omega
    · omega

/-- Each record can cover at most B proposed starts. -/
theorem pause_cover (s : State) (a b c d : Int) (T B N : Nat) :
    N ≤ quietCount s a b c d T B N+B*(events s a b c d T (N+B-1)).length := by
  induction B generalizing T with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    induction N with
    | zero => simp [quietCount]
    | succ n ih =>
      rw [quietCount,show events s a b c d (T+n) 0=[] by simp [events]]
      simp;omega
  | succ k ih =>
    specialize ih (T+1)
    have hs := shift s a b c d T k N
    have h0 := events_subwindow s a b c d (Nat.le_refl T)
      (show T+N≤T+(N+(k+1)-1) by omega)
    by_cases hn : N=0
    · omega
    have h1 := events_subwindow s a b c d (show T≤T+1 by omega)
      (show T+1+(N+k-1)≤T+(N+(k+1)-1) by omega)
    have hm := Nat.mul_le_mul_left k h1
    rw [Nat.succ_mul]
    omega

theorem quiet_count (h : InkRectangle s a b c d) (T B N : Nat) :
    21*N+B*margin s a b c d T ≤
      21*quietCount s a b c d T B N+B*(N+B-1+615) := by
  have hk := Nat.mul_le_mul_left 21 (pause_cover s a b c d T B N)
  have hh := Nat.mul_le_mul_left B (twenty_one_events h T (N+B-1))
  rw [Nat.mul_add,Nat.mul_left_comm] at hk
  rw [Nat.mul_add] at hh
  omega

/-- Uniform lower density at least 1/21, with finite-window correction. -/
theorem quiet_twenty_count (h : InkRectangle s a b c d) (T N : Nat) :
    N+20*margin s a b c d T ≤ 21*quietCount s a b c d T 20 N+12680 := by
  have := quiet_count h T 20 N
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.empty_iff
#print axioms LangtonsAnt.FinitePassage.Span.aligned_quiet
#print axioms LangtonsAnt.FinitePassage.Span.quiet_twenty
#print axioms LangtonsAnt.FinitePassage.Span.quiet_twenty_wide
#print axioms LangtonsAnt.FinitePassage.Span.pause_cover
#print axioms LangtonsAnt.FinitePassage.Span.quiet_count
#print axioms LangtonsAnt.FinitePassage.Span.quiet_twenty_count
