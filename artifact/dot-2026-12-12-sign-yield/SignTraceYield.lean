import SignYieldTrack

/-!
# The 104 adapter, with the finite-limit bridge explicit

The small packet deliberately does not import the period classifier.
Each criterion uses a fixed starting point a, for example a=0.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Bridge104 (s : State) :=
  Stable s 104 → (∃ z, Cluster s z ∧ Supply z) → EventuallyStandard s

theorem standard_outputs (he : EventuallyStandard s) (a : Nat) :
    Stable s 104 ∧ Follows s a ∧ AtSlope s 104 a ∧
      (∀ z, Cluster s z → ∀ b, Tracks s z a b) := by
  obtain ⟨_,_,_,hx,_⟩ := he
  have hh := physical hx
  exact ⟨from_full hh,follows hh (by omega) a,at_slope hh (by omega) a,
    fun _ hz => tracks hh (by omega) hz a⟩

theorem standard_follows (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Stable s 104 ∧ Follows s a := by
  constructor
  · intro he
    obtain ⟨h,hh,_⟩ := standard_outputs he a
    exact ⟨h,hh⟩
  rintro ⟨h,hh⟩
  exact hb h (finite_limit hs h (by omega) (.inl hh))

theorem standard_slope (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Stable s 104 ∧ AtSlope s 104 a := by
  constructor
  · intro he
    obtain ⟨h,_,hh,_⟩ := standard_outputs he a
    exact ⟨h,hh⟩
  rintro ⟨h,hh⟩
  exact hb h (finite_limit hs h (by omega) (.inr (.inl hh)))

theorem standard_tracks (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Stable s 104 ∧ ∃ z b, Cluster s z ∧ Tracks s z a b := by
  constructor
  · intro he
    obtain ⟨h,_,_,hh⟩ := standard_outputs he a
    obtain ⟨z,hz⟩ := Limit.each s (by omega : 0<104)
    exact ⟨h,z,0,hz.2.cluster,hh z hz.2.cluster 0⟩
  rintro ⟨h,hh⟩
  exact hb h (finite_limit hs h (by omega) (.inr (.inr hh)))

theorem nonstandard (hs : Supply s) (hb : Bridge104 s) (h : Stable s 104)
    (hn : ¬EventuallyStandard s) :
    ∃ D, 0<D ∧ ∀ a, ∃ C, Deficit s D a C :=
  deficit hs h (by omega) (fun z hz hf => hn (hb h ⟨z,hz,hf⟩))

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
