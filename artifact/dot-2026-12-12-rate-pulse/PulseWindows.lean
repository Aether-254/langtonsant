import PassageEnclosed

/-!
# Counting defects of sliding windows

At the critical length 21 an interval with no empty starts would have
to be very close to a rigid train of records with spacing 21. The
following counting argument uses exact integer windows, not limits.
-/
namespace LangtonsAnt.FinitePassage.Span

/-- Total incidences between N successive starts and the records
in their respective B-step windows. A tick may count up to B times. -/
def load (s : State) (a b c d : Int) (T B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => load s a b c d T B n + (events s a b c d (T+n) B).length

/-- The cost of a window with k records is k if k>0, and 2 otherwise.
The minimum cost 1 is attained only by singleton windows. -/
def score (s : State) (a b c d : Int) (T B N : Nat) : Nat :=
  load s a b c d T B N+2*quietCount s a b c d T B N

theorem score_add (s : State) (a b c d : Int) (T B M N : Nat) :
    score s a b c d T B (M+N) =
    score s a b c d T B M+score s a b c d (T+M) B N := by
  unfold score
  induction N with
  | zero => simp [load,quietCount]
  | succ n ih =>
    rw [←Nat.add_assoc]
    simp only [load,quietCount,←Nat.add_assoc T M n]
    omega

theorem score_min (s : State) (a b c d : Int) (T B N : Nat) :
    N≤score s a b c d T B N ∧
    (score s a b c d T B N=N → ∀ i<N, (events s a b c d (T+i) B).length=1) := by
  induction N with
  | zero => exact ⟨Nat.zero_le _,fun _ _ hi => by omega⟩
  | succ n ih =>
    have hs : score s a b c d T B (n+1) =
        score s a b c d T B n + (events s a b c d (T+n) B).length+
        2*(if events s a b c d (T+n) B=[] then 1 else 0) := by
      rw [score,load,quietCount,score];omega
    have h := ih.1
    split at hs
    · exact ⟨by omega,by intro;omega⟩
    · next hn =>
      have hp := List.length_pos_iff.mpr hn
      refine ⟨by omega,fun hq i hi => ?_⟩
      by_cases he : i=n
      · rw [he];omega
      exact ih.2 (by omega) _ (by omega)

private theorem load_shift (s : State) (a b c d : Int) (T B N : Nat) :
    load s a b c d T (B+1) N =
      load s a b c d (T+1) B N+(events s a b c d T N).length := by
  induction N with
  | zero => simp [load,events]
  | succ n ih =>
    rw [load,load,ih,show T+1+n=T+n+1 by omega]
    have he := event_change s a b c d T (n+1)
    rw [←Nat.add_assoc,extent_step,event_change] at he
    have hb := event_change s a b c d (T+n) (B+1)
    rw [show T+n+(B+1)=T+n+1+B by omega,event_change,extent_step] at hb
    omega

theorem load_bound (s : State) (a b c d : Int) (T B N : Nat) :
    load s a b c d T B N ≤ B*(events s a b c d T (N+B-1)).length := by
  induction B generalizing T with
  | zero =>
    rw [Nat.zero_mul]
    induction N with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [load,show events s a b c d (T+n) 0=[] by simp [events]];simp;omega
  | succ k ih =>
    by_cases hn : N=0
    · subst N;simp [load]
    have h0 := events_subwindow s a b c d (Nat.le_refl T)
      (show T+N≤T+(N+(k+1)-1) by omega)
    have h1 := events_subwindow s a b c d (show T≤T+1 by omega)
      (show T+1+(N+k-1)≤T+(N+(k+1)-1) by omega)
    have hm := Nat.mul_le_mul_left k h1
    specialize ih (T+1)
    rw [load_shift,Nat.succ_mul]
    omega

theorem score_cap {s : State} {a b c d : Int} (h : InkRectangle s a b c d) (T N : Nat) :
    score s a b c d T 21 N+margin s a b c d T ≤ N+635+2*quietCount s a b c d T 21 N := by
  have hb := load_bound s a b c d T 21 N
  have he := twenty_one_events h T (N+21-1)
  unfold score
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.score_add
#print axioms LangtonsAnt.FinitePassage.Span.score_min
#print axioms LangtonsAnt.FinitePassage.Span.load_bound
#print axioms LangtonsAnt.FinitePassage.Span.score_cap
