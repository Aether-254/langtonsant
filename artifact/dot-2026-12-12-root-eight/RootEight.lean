import RootEightCert
import RootCeiling
import RootExamples

/-!
# Uniform site occupation and exact prefix deadlines

The tested cap bounds any window on any board. The offset is best
possible for the displayed slope. In a short rational interval the
lengths satisfying every prefix test are characterized exactly, by a
single finite-support witness and the universal upper bound.
-/

namespace LangtonsAnt.RangePower.Root

theorem eight_ceiling (s : State) (p : Point) (n : Nat) :
    42*visits s n p ≤ 5*n+111 := ceiling eight_checked s p n

theorem eight_windows (s : State) (p : Point) (T n : Nat) :
    42*Occupation.count s T n p ≤ 5*n+111 := eight_ceiling (run s T) p n

theorem eight_offset (K : Nat) :
    (∀ s p n, 42*visits s n p ≤ 5*n+K) ↔ 111 ≤ K := by
  constructor
  · intro h
    have he := h (sample eightCells) O 45
    rw [eight_witness] at he
    omega
  · intro h s p n
    have := eight_ceiling s p n
    omega

theorem eight_finite_offset (K : Nat) :
    (∀ s, FiniteSupport s.board → ∀ p n, 42*visits s n p ≤ 5*n+K) ↔ 111 ≤ K := by
  constructor
  · intro h
    have he := h (sample eightCells) (sample_finite _) O 45
    rw [eight_witness] at he
    omega
  · exact fun h s _ => (eight_offset K).mpr h s

theorem eight_uniform : UniformGap 1 8 :=
  root_gap eight_checked (by decide)

theorem eight_all (s : State) (p : Point) : ¬Through s p 1 8 81 :=
  threshold eight_checked (by decide) (by decide) s p

theorem eight_bad_prefix (s : State) (p : Point) :
    ∃ k, 0 < k ∧ k ≤ 81 ∧ 8*visits s k p < k := by
  have he := eight_all s p
  simp only [Through,Classical.not_forall,Nat.not_le,Nat.one_mul] at he
  obtain ⟨k,hk,hu⟩ := he
  exact ⟨k,by omega,hk,hu⟩

theorem interval_exact {c L n : Nat} (lo : 5*L < 42*c) (hi : 8*c ≤ L) :
    (∃ s p, Through s p c L n) ↔ c*n ≤ L*10 := by
  constructor
  · rintro ⟨s,p,h⟩
    exact h.cap eight_checked lo
  · exact fun hn => ⟨_,_,interval_witness hi hn⟩

theorem interval_finite {c L n : Nat} (lo : 5*L < 42*c) (hi : 8*c ≤ L) :
    (∃ s, Canonical s ∧ FiniteSupport s.board ∧ Through s O c L n) ↔ c*n ≤ L*10 := by
  constructor
  · rintro ⟨s,_,_,h⟩
    exact h.cap eight_checked lo
  · exact fun hn => ⟨_,sample_canonical _,sample_finite _,interval_witness hi hn⟩

theorem eight_exact (n : Nat) : (∃ s p, Through s p 1 8 n) ↔ n ≤ 80 := by
  simpa only [Nat.one_mul] using
    (interval_exact (c:=1) (L:=8) (n:=n) (by decide) (by decide))

theorem eight_strict_exact (n : Nat) : (∃ s p, Rising s p 42 5 n) ↔ n ≤ 83 := by
  constructor
  · rintro ⟨s,p,h⟩
    by_cases hn : 0 < n
    · have hh := (h.bound eight_checked).1
      have he := h n hn (Nat.le_refl _)
      omega
    · omega
  · intro hn
    exact ⟨sample tenCells,O,fun k hk he => strict_witness k hk (by omega)⟩

end LangtonsAnt.RangePower.Root
