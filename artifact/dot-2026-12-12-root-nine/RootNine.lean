import ProfileCert
import ProfileSamples
import RootLines

/-!
# Uniform 11/100 local-time bound, optimal offsets, exact high thresholds

The 11/100 endpoint is admitted for the affine bound, but excluded
from the rational deadline table. Prefix tests count the queried site
only; the terminal pose does not count.
-/

namespace LangtonsAnt.RangePower.Root

private theorem examples : Profile.Examples := fun _ h => Profile.samples h

theorem nine_ceiling (s : State) (p : Point) (n : Nat) :
    100*visits s n p ≤ 11*n+305 :=
  (Profile.covered Profile.checked).ceiling s p n

theorem nine_windows (s : State) (p : Point) (T n : Nat) :
    100*Occupation.count s T n p ≤ 11*n+305 :=
  nine_ceiling (run s T) p n

theorem affine_iff {a b K : Nat} (ha : 11*a ≤ 100*b) :
    (∀ s p n, a*visits s n p ≤ b*n+K) ↔ Lines.offset a b ≤ K :=
  Lines.line_iff Profile.checked examples ha

theorem affine_finite_iff {a b K : Nat} (ha : 11*a ≤ 100*b) :
    (∀ s, FiniteSupport s.board → ∀ p n, a*visits s n p ≤ b*n+K) ↔
      Lines.offset a b ≤ K :=
  Lines.finite_iff Profile.checked examples ha

theorem nine_offset (K : Nat) :
    (∀ s p n, 9*visits s n p ≤ n+K) ↔ 27 ≤ K := by
  simpa only [Nat.one_mul,show Lines.offset 9 1=27 by decide] using
    (affine_iff (a:=9) (b:=1) (K:=K) (by decide))

theorem nine_peak_offset (K : Nat) :
    (∀ s p n, 100*visits s n p ≤ 11*n+K) ↔ 305 ≤ K :=
  affine_iff (by decide)

theorem nine_uniform : UniformGap 1 9 := by
  refine ⟨200,5490,by decide,?_⟩
  intro s p n hn
  have := nine_ceiling s p n
  omega

variable {c L n : Nat} {s : State} {p : Point}

theorem profile_bound (hd : 11*L < 100*c) (h : Through s p c L n) :
    visits s n p ≤ Profile.quota c L ∧ n ≤ Profile.horizon c L :=
  Profile.upper Profile.checked hd h

theorem profile_exact (hd : 11*L < 100*c) :
    (∃ s p, Through s p c L n) ↔ n ≤ Profile.horizon c L :=
  Profile.exact_of Profile.checked examples hd

theorem profile_finite (hd : 11*L < 100*c) :
    (∃ s, Canonical s ∧ FiniteSupport s.board ∧ Through s O c L n) ↔
      n ≤ Profile.horizon c L := by
  constructor
  · rintro ⟨s,_,_,h⟩
    exact (profile_bound hd h).2
  · exact Profile.lower examples hd

theorem profile_test (hd : 11*L < 100*c) :
    test c L n=true ↔ n ≤ Profile.horizon c L :=
  Profile.test_of Profile.checked examples hd

theorem profile_attained (hd : 11*L < 100*c) (he : c ≤ L) :
    ∃ s, Canonical s ∧ FiniteSupport s.board ∧ Through s O c L (Profile.horizon c L) ∧
      visits s (Profile.horizon c L) O=Profile.quota c L :=
  Profile.quota_attained Profile.checked examples hd he

theorem nine_exact (n : Nat) : (∃ s p, Through s p 1 9 n) ↔ n ≤ 135 :=
  profile_exact (by decide)

theorem nine_bad_prefix (s : State) (p : Point) :
    ∃ k, 0 < k ∧ k ≤ 136 ∧ 9*visits s k p < k := by
  have he : ¬Through s p 1 9 136 := by
    intro ht
    have := (nine_exact 136).mp ⟨s,p,ht⟩
    omega
  simp only [Through,Classical.not_forall,Nat.not_le,Nat.one_mul] at he
  obtain ⟨k,hk,hu⟩ := he
  exact ⟨k,by omega,hk,hu⟩

theorem profile_strict (n : Nat) : (∃ s p, Rising s p 100 11 n) ↔ n ≤ 136 := by
  constructor
  · rintro ⟨s,p,h⟩
    by_cases hn : 0 < n
    · have hv := (Profile.covered Profile.checked s p n h).1
      have he := h n hn (Nat.le_refl _)
      omega
    · omega
  · intro hn
    obtain ⟨s,p,ht⟩ := (nine_exact 135).mpr (Nat.le_refl _)
    refine ⟨s,p,?_⟩
    intro k hk he
    by_cases hu : k ≤ 135
    · have := ht k hu
      omega
    · have hh := ht 135 (Nat.le_refl _)
      have hs := split s p 135 (k-135)
      rw [Nat.add_sub_of_le (by omega : 135 ≤ k)] at hs
      omega

end LangtonsAnt.RangePower.Root
