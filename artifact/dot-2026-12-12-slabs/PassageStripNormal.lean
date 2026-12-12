import PassageObliqueTube

/-!
# The specified strip normal annihilates the certified drift

The rational strip can be imposed only on a suffix. The returned word
is parallel to that *same* strip, not merely to some other oblique line.
-/
namespace LangtonsAnt.FinitePassage

theorem bounded_form_zero_on_drift {s : State} {a b : Int} {M U T P : Nat} {v : Point}
    (hb : ∀ n, U ≤ n → (linearForm a b (run s n).pos).natAbs ≤ M)
    (hh : HighwayFrom s T P v) : linearForm a b v = 0 := by
  let i := T+U
  let f := fun k => linearForm a b (run s (i+P*k)).pos
  have hf (k : Nat) : (f k).natAbs ≤ M := hb _ (by dsimp [i]; omega)
  have hs (k : Nat) : f (k+1) = f k + linearForm a b v := by
    unfold f
    rw [Nat.mul_succ,← Nat.add_assoc,(hh (i+P*k) (by dsimp [i]; omega)).1,
      linearForm_add]
  have h₀ := hf 0
  have h₁ := hf (2*M+1)
  by_cases hpos : 0 < linearForm a b v
  · have grow (k : Nat) : f 0 + k ≤ f k := by
      induction k with
      | zero => simp
      | succ k ih => rw [hs]; omega
    have := grow (2*M+1)
    omega
  · by_cases hneg : linearForm a b v < 0
    · have fall (k : Nat) : f k + k ≤ f 0 := by
        induction k with
        | zero => simp
        | succ k ih => rw [hs]; omega
      have := fall (2*M+1)
      omega
    · omega

theorem nonaxial_parallel_of_strip {s : State} (hf : FiniteSupport s.board)
    {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) {M U : Nat}
    (h : ∀ n, U ≤ n → (linearForm a b (run s n).pos).natAbs ≤ M) :
    ∃ (T P : Nat) (v : Point), U ≤ T ∧ 0 < P ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
      linearForm a b v = 0 ∧ HighwayFrom s T P v ∧
      ∀ n, T ≤ n → readColor s (n+P) = readColor s n := by
  have ht : ObliqueTube (run s U) :=
    ⟨a,b,ha,hb,M,fun n => by rw [← run_add]; exact h _ (by omega)⟩
  obtain ⟨t,P,v,hp,hx,hy,hh⟩ :=
    (tube_iff_nonaxial (finiteSupport_run s hf U)).mp ht
  have hu : HighwayFrom s (U+t) P v := by
    intro n hn
    have h₁ := hh (n-U) (by omega)
    rw [← run_add, ← run_add, show U+(n-U+P)=n+P by omega,
      show U+(n-U)=n by omega] at h₁
    exact h₁
  exact ⟨U+t,P,v,by omega,hp,hx,hy,bounded_form_zero_on_drift h hu,hu,
    fun _ hn => hu.reads_periodic hn⟩

/-- The same test in lower/upper, rather than centered, coordinates. -/
theorem oblique_strip_translation {s : State} (hf : FiniteSupport s.board)
    {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) {lo hi : Int} {U : Nat}
    (h : ∀ n, U ≤ n → lo ≤ linearForm a b (run s n).pos ∧
      linearForm a b (run s n).pos ≤ hi) :
    ∃ (T P : Nat) (v : Point), U ≤ T ∧ 0 < P ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
      linearForm a b v = 0 ∧ HighwayFrom s T P v ∧
      ∀ n, T ≤ n → readColor s (n+P) = readColor s n := by
  apply nonaxial_parallel_of_strip hf ha hb (M := lo.natAbs+hi.natAbs)
  intro n hn
  have := h n hn
  omega

#print axioms bounded_form_zero_on_drift
#print axioms nonaxial_parallel_of_strip
#print axioms oblique_strip_translation
end LangtonsAnt.FinitePassage

