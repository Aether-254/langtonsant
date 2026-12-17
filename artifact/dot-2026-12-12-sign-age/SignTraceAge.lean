import SignAgeRate

/-!
# Fixed-period equivalences for finite source supply

The age targets, the tested block index and the required number
of black sites may all vary after the one length D is chosen.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s : State} {P D : Nat}

theorem anchor_iff (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    Unlimited s ↔ ∃ D, 0<D ∧ FrequentOld s P D :=
  ⟨fixed hs h hp,fun ⟨_,_,hh⟩ => hh.infinite⟩

theorem dense_iff (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    Unlimited s ↔ ∃ D, 0<D ∧ ∀ z, Cluster s z → Dense z D := by
  constructor
  · intro hu
    obtain ⟨D,hd,he⟩ := fixed hs h hp hu
    exact ⟨D,hd,fun _ => he.dense⟩
  rintro ⟨_,_,hh⟩ z hz
  exact (hh z hz).infinite

theorem linear_iff (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    Unlimited s ↔ ∃ D, 0<D ∧ Rate s D := by
  constructor
  · intro hu
    obtain ⟨D,hd,he⟩ := fixed hs h hp hu
    exact ⟨D,hd,he.rate⟩
  rintro ⟨_,_,hh⟩
  exact hh.infinite

theorem bundle (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ FrequentOld s P D ∧ Rate s D ∧
      ∀ z, Cluster s z → Dense z D := by
  obtain ⟨D,hd,he⟩ := fixed hs h hp hu
  exact ⟨D,hd,he,he.rate,fun _ => he.dense⟩

theorem finite_source (hf : FiniteSupport s.board) (h : Stable s P) (hp : 0<P)
    (hu : Unlimited s) :
    ∃ D, 0<D ∧ ∀ T A, ∃ B, ∀ n, B≤n →
      ∃ i j, T≤i ∧ i+A<n ∧ n<j ∧ j<n+D ∧
        Next s i j ∧ readColor s i=false ∧ readColor s j=true ∧
        Sink s P (i%P) ∧ Source s P (j%P) := by
  obtain ⟨D,hd,he⟩ := fixed (Supply.of_finite hf) h hp hu
  exact ⟨D,hd,ends_at he⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age
