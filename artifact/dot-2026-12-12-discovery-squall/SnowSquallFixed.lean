import SnowSquall

/-!
# Arbitrarily late three-site bursts on every finite seed

Choose the level above all heights seen up to the requested
time and the late-safety cutoff. The ant reaches it since
the signed diagonal is unbounded above. All arguments refer
to this one starting state, with no reset at the record.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Squall
open Survey Ink Late

variable {s : State} {a b : Bool} {t : Nat}

theorem cofinal_in (hf : FiniteSupport s.board) (hu : Above s a b) (M : Nat) (Y : Int) :
    ∃ t K, M<t+1 ∧ Y<K ∧ Aligned s a b K ∧
      Record s a b (t+1) K ∧ Record s a b (t+2) (K+1) ∧
      height a b (run s (t+3)).pos=K ∧ Triple s (t+1) ∧
      (run s (t+4)).pos=(run s t).pos := by
  obtain ⟨A,hA⟩ := Late.cutoff hf
  obtain ⟨B,hB⟩ := above_prefix s a b (max A M)
  obtain ⟨K,hK,ha⟩ := higher s a b (max B Y)
  obtain ⟨j,hj,hp⟩ := exists_first_nat (fun i => K≤height a b (run s i).pos) (hu K)
  have ht : max A M<j := by
    apply Nat.lt_of_not_ge
    intro he
    have := hB j he
    omega
  cases j with
  | zero => omega
  | succ t =>
    refine ⟨t,K,by omega,by omega,ha,?_⟩
    exact at_level ha hj (fun i hi => Int.lt_of_not_ge (hp i hi)) (fun i hi => hA i (by omega))

theorem cofinal (hf : FiniteSupport s.board) (M : Nat) :
    ∃ T, M<T ∧ Triple s T := by
  obtain ⟨a,b,hu⟩ := diagonal s
  obtain ⟨t,_,ht,_,_,_,_,_,hh,_⟩ := cofinal_in hf hu M 0
  exact ⟨t+1,ht,hh⟩

private theorem discovery (h : First s t) : reach s (t+1)=reach s t+1 := by
  unfold reach
  rw [advance,fresh_iff.mpr h] <;> rfl

theorem Triple.volume (h : Triple s t) : gain s t 3=3 := by
  unfold gain
  rw [discovery h.three,discovery h.two,discovery h.one]
  omega

theorem Triple.white_sites (h : Triple s t) : marks s t 3=0 := by
  have hw : white s (t+3)=white s t+3 := by
    rw [white_step s (t+2),white_step s (t+1),white_step s t]
    unfold tick
    rw [fresh_iff.mpr h.one,fresh_iff.mpr h.two,fresh_iff.mpr h.three,
       h.colors.1,h.colors.2.1,h.colors.2.2] <;> rfl
  have hx := h.volume
  unfold gain at hx
  have := balance s t 3
  omega

theorem bursts (hf : FiniteSupport s.board) (M : Nat) :
    ∃ T, M<T ∧ gain s T 3=3 ∧ marks s T 3=0 := by
  obtain ⟨T,hT,h⟩ := cofinal hf M
  exact ⟨T,hT,h.volume,h.white_sites⟩

#print axioms cofinal_in
#print axioms cofinal
#print axioms Triple.volume
#print axioms Triple.white_sites
#print axioms bursts
end LangtonsAnt.Oblique.Clock.Snow.Wake.Squall

/-!
# Exact eventual intercept for each fixed run

The run-specific cutoff precedes arbitrarily many witnesses
of equality on the very same run.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Squall
open Survey

variable {s : State} {C k : Nat}

theorem fixed (hf : FiniteSupport s.board) :
    (∃ M, ∀ T, M≤T → ∀ n, 5*gain s T n≤3*n+C) ↔ 6≤C := by
  constructor
  · rintro ⟨M,h⟩
    obtain ⟨T,ht,hv,_⟩ := bursts hf M
    have := h T (Nat.le_of_lt ht) 3
    omega
  intro hc
  obtain ⟨M,h⟩ := Windward.eventual hf
  refine ⟨M,?_⟩
  intro T ht n
  have := h T ht n
  omega

theorem all_fresh (hf : FiniteSupport s.board) :
    (∀ M, ∃ T, M<T ∧ gain s T k=k) ↔ k≤3 := by
  constructor
  · intro h
    obtain ⟨M,h₀⟩ := Windward.eventual hf
    obtain ⟨T,ht,hv⟩ := h M
    have := h₀ T (Nat.le_of_lt ht) k
    omega
  intro hk M
  obtain ⟨T,ht,hv,_⟩ := bursts hf M
  refine ⟨T,ht,?_⟩
  have h₁ := gap s T k
  have h₂ := gap s (T+k) (3-k)
  rw [show T+k+(3-k)=T+3 by omega] at h₂
  unfold gain at hv ⊢
  omega

theorem equality (hf : FiniteSupport s.board) :
    ∀ M, ∃ T, M<T ∧ (∀ n, 5*gain s T n≤3*n+6) ∧ 5*gain s T 3=3*3+6 := by
  intro M
  obtain ⟨A,hA⟩ := Windward.eventual hf
  obtain ⟨T,ht,hv,_⟩ := bursts hf (max M A)
  exact ⟨T,by omega,hA T (by omega),by omega⟩

#print axioms fixed
#print axioms all_fresh
#print axioms equality
end LangtonsAnt.Oblique.Clock.Snow.Wake.Squall
