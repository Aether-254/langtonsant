import HistoryLimit

/-!
# Exact phase transfer under arbitrary changes of observation box
-/
namespace LangtonsAnt.FinitePassage.Span.History

/-- The comparator retains the origin T even when agreement starts later. -/
def Late (s : State) (p : Box) (T : Nat) (f : Nat → Bool) :=
  ∃ N, ∀ n≥N, bit s p (T+n)=f n

variable {s : State} {p q : Box} {T U P Q : Nat} {f g : Nat → Bool}

theorem Late.change (h : Late s p T f) (q : Box) : Late s q T f := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := eventually s q p
  exact ⟨N+M,fun n hn => (hM _ (by omega)).trans (hN _ (by omega))⟩

theorem same_origin (s : State) (p q : Box) (T : Nat) (f : Nat → Bool) :
    Late s p T f ↔ Late s q T f :=
  ⟨fun h => h.change q,fun h => h.change p⟩

private theorem iterate (h : ∀ i, f (i+P)=f i) (i k : Nat) :
    f (P*k+i)=f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Nat.add_right_comm,h,ih]

theorem aligned (h : Late s p T f) (q : Box) (hp : 0<P) (hf : ∀ n, f (n+P)=f n) :
    ∃ K, ∀ k≥K, ∀ i, bit s q (T+P*k+i)=f i := by
  obtain ⟨K,hK⟩ := h.change q
  refine ⟨K,fun k hk i => ?_⟩
  have := Nat.le_mul_of_pos_left k hp
  rw [Nat.add_assoc,hK _ (by omega),iterate hf]

theorem common (hf : Late s p T f) (hg : Late s q T g)
    (hp : 0<P) (hq : 0<Q)
    (fp : ∀ n, f (n+P)=f n) (gq : ∀ n, g (n+Q)=g n) : f=g := by
  obtain ⟨A,ha⟩ := aligned hf p hp fp
  obtain ⟨B,hb⟩ := aligned hg p hq gq
  let k := A+B
  have he : P*(Q*k)=Q*(P*k) := Nat.mul_left_comm _ _ _
  have hu : A≤Q*k := Nat.le_trans (by unfold k;omega) (Nat.le_mul_of_pos_left _ hq)
  have hv : B≤P*k := Nat.le_trans (by unfold k;omega) (Nat.le_mul_of_pos_left _ hp)
  funext i
  rw [←ha _ hu i,he,hb _ hv]

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.Late.change
#print axioms LangtonsAnt.FinitePassage.Span.History.same_origin
#print axioms LangtonsAnt.FinitePassage.Span.History.aligned
#print axioms LangtonsAnt.FinitePassage.Span.History.common
