import QuietExposure

/-!
# Monotone exposure offsets for all widths

If W≥a, increasing W only makes exposure more restrictive.
For W≤a use the already known unit growth of Q. Together,
P(W,a)−W is nondecreasing, and it can change only when the
width reaches a multiple of four.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Start (peak)
open Lag (round)

def Bounded (a : Nat) := ∃ B : Nat, ∀ W, peak W a≤W+B
def Stable (a : Nat) := ∃ B T : Nat, ∀ W≥T, peak W a=W+B

variable {a V W K : Nat}

theorem late (hV : 0<V) (ha : a≤V) (h : V≤W) : offset V a≤offset W a := by
  have hu := (budget (by omega : 0<W) (by omega : a≤W)).mp (Nat.le_refl _)
  apply (budget hV ha).mpr
  intro f hc
  obtain ⟨j,hj,he⟩ := hu f hc
  exact ⟨j,hj,he.1,fun k hk hv => he.2 k hk (by omega)⟩

theorem early (ha : W≤a) (h : V≤W) : offset V a≤offset W a := by
  have hs := Width.monotone h
  unfold offset
  rw [Start.filled (by omega : V≤a),Start.filled ha]
  omega

theorem mono (h : V≤W) (a : Nat) : offset V a≤offset W a := by
  by_cases hv : V=0
  · rw [hv,offset,Skew.zero,Nat.add_zero,Nat.sub_zero]
    exact base W a
  by_cases ha : a≤V
  · exact late (by omega) ha h
  by_cases hw : W≤a
  · exact early hw h
  exact Nat.le_trans (early (Nat.le_refl a) (by omega : V≤a))
    (late (by omega) (Nat.le_refl a) (by omega))

theorem slope (h : V≤W) (a : Nat) : peak V a+(W-V)≤peak W a := by
  have := mono h a
  have := balance V a
  have := balance W a
  omega

theorem step (W a : Nat) : offset W a=offset (round W) a := by
  have := Lag.clip W
  unfold offset
  rw [Skew.rounded W a]
  omega

theorem horizon (K a : Nat) :
    (∀ W, offset W a≤K) ↔ ∀ W, 0<W → a≤W → offset W a≤K := by
  constructor
  · exact fun h W _ _ => h W
  · intro h W
    exact Nat.le_trans (mono (by omega : W≤W+a+1) a) (h _ (by omega) (by omega))

theorem ceiling (a : Nat) : Bounded a ↔ ∃ K, ∀ W, offset W a≤K := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨a+B,fun W => ?_⟩
    have := h W
    have := balance W a
    omega
  · rintro ⟨K,h⟩
    refine ⟨K-a,fun W => ?_⟩
    have := h W
    have := balance W a
    omega

theorem attained (h : ∀ W, offset W a≤K) :
    ∃ T, ∀ W≥T, offset W a=offset T a := by
  induction K with
  | zero =>
    refine ⟨0,fun W _ => ?_⟩
    have := h W
    have := h 0
    omega
  | succ K ih =>
    by_cases ht : ∃ T, offset T a=K+1
    · obtain ⟨T,he⟩ := ht
      refine ⟨T,fun W hW => ?_⟩
      have := mono hW a
      have := h W
      omega
    apply ih
    intro W
    have hn : offset W a≠K+1 := fun he => ht ⟨W,he⟩
    have := h W
    omega

theorem stable (a : Nat) : Stable a ↔ Bounded a := by
  constructor
  · rintro ⟨B,T,h⟩
    refine ⟨B,fun W => ?_⟩
    by_cases ht : T≤W
    · exact Nat.le_of_eq (h W ht)
    have := slope (by omega : W≤T) a
    have := h T (Nat.le_refl _)
    omega
  · intro h
    obtain ⟨K,hk⟩ := (ceiling a).mp h
    obtain ⟨T,ht⟩ := attained hk
    refine ⟨offset T a-a,T,fun W hW => ?_⟩
    have := ht W hW
    have := base T a
    have := balance W a
    omega

end LangtonsAnt.BlackCountBound.Sluice.Scars
