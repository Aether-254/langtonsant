import PassageSchedule

/-!
# Gaps between frontier events

A finite row of occupied time blocks already implies a witnessed tail
when the row is sufficiently long. On a nontranslating run every time
window of the indicated length therefore contains a whole aligned
empty block. Conversely, any translation gives bounded gaps.
-/
namespace LangtonsAnt.FinitePassage.Span

theorem extent_mono (s : State) (a b c d : Int) {i j : Nat} (hi : i≤j) :
    extent s a b c d i ≤ extent s a b c d j := by
  have h := event_change s a b c d i (j-i)
  rw [Nat.add_sub_of_le hi] at h
  omega

theorem events_subwindow (s : State) (a b c d : Int)
    {T N t n : Nat} (ht : T≤t) (hn : t+n≤T+N) :
    (events s a b c d t n).length ≤ (events s a b c d T N).length := by
  have hi := extent_mono s a b c d ht
  have hf := extent_mono s a b c d hn
  rw [event_change,event_change] at hf
  omega

theorem blocks_count {s : State} {a b c d : Int} {T B M : Nat}
    (hc : ∀ j<M, 0<(events s a b c d (T+B*j) B).length) :
    M≤(events s a b c d T (B*M)).length := by
  induction M with
  | zero => omega
  | succ m ih =>
    have hh := ih (fun j hj => hc j (by omega))
    have hm := hc m (by omega)
    have he := event_change s a b c d T (B*(m+1))
    rw [Nat.mul_succ,←Nat.add_assoc,event_change,event_change] at he
    rw [Nat.mul_succ]
    omega

/-- Arbitrary finite block criterion with a computable integer gate. -/
theorem blocks_trigger {s : State} {a b c d : Int} {T B M : Nat}
    (h : InkRectangle s a b c d) (hm : 0<M)
    (hg : 2*B<recordCharge (B*M))
    (hc : ∀ j<M, 0<(events s a b c d (T+B*j) B).length) :
    Witnessed s (T+B*M) := by
  apply event_trigger h
  rw [←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hg hm)
    (Nat.mul_le_mul_left _ (blocks_count hc))

def blocks (B : Nat) : Nat := 2^(2^(B+1))

theorem blocks_gate {B : Nat} (hb : 0<B) : 2*B<recordCharge (B*blocks B) := by
  have h := Nat.le_mul_of_pos_left (blocks B) hb
  have hm := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le
    (show 0<blocks B from Nat.two_pow_pos _) h))).mpr h
  have hk := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hm))).mpr hm
  exact Nat.lt_of_lt_of_le (show 2*B<2*(B*blocks B).log2.log2 by omega) (Nat.le_max_left _ _)

/-- A silent block of length B inside every window of length B·blocks B,
unless a translating tail has already been witnessed by its end. -/
theorem quiet_block {s : State} {a b c d : Int} (h : InkRectangle s a b c d)
    (T B : Nat) (hb : 0<B) (hn : ¬Witnessed s (T+B*blocks B)) :
    ∃ j<blocks B, events s a b c d (T+B*j) B=[] := by
  apply Classical.byContradiction
  intro he
  apply hn
  apply blocks_trigger h (Nat.two_pow_pos _) (blocks_gate hb)
  intro j hj
  exact List.length_pos_iff.mpr (fun hz => he ⟨j,hj,hz⟩)

/-- Bounded *all-time* gaps, including the transient. -/
def Syndetic (s : State) (a b c d : Int) : Prop :=
  ∃ B : Nat, 0<B ∧ ∀ T : Nat, 0<(events s a b c d T B).length

theorem syndetic {s : State} (h : PeriodicTail s) (a b c d : Int) :
    Syndetic s a b c d := by
  obtain ⟨T,P,v,hp,hh⟩ := h
  obtain ⟨U,_,_,hw⟩ := event_schedule hh a b c d
  refine ⟨U+P,by omega,?_⟩
  intro t
  have he := hw (t+U) (by omega) 1
  rw [Nat.mul_one,Nat.one_mul] at he
  apply Nat.lt_of_lt_of_le _ (events_subwindow s a b c d
    (show t≤t+U by omega) (show t+U+P≤t+(U+P) by omega))
  rw [he]
  have hne := hh.drift_ne_zero hp
  obtain ⟨x,y⟩ := v
  simp only [ne_eq,Prod.mk.injEq] at hne
  omega

theorem syndetic_iff {s : State} {a b c d : Int} (h : InkRectangle s a b c d) :
    Syndetic s a b c d ↔ PeriodicTail s := by
  refine ⟨?_,fun hp => syndetic hp a b c d⟩
  rintro ⟨B,hb,hc⟩
  exact (blocks_trigger (T := 0) h (Nat.two_pow_pos _) (blocks_gate hb)
    (fun j _ => hc _)).periodic

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.events_subwindow
#print axioms LangtonsAnt.FinitePassage.Span.blocks_trigger
#print axioms LangtonsAnt.FinitePassage.Span.blocks_gate
#print axioms LangtonsAnt.FinitePassage.Span.quiet_block
#print axioms LangtonsAnt.FinitePassage.Span.syndetic
#print axioms LangtonsAnt.FinitePassage.Span.syndetic_iff
