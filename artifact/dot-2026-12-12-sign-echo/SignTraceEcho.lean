import SignEchoArray

/-!
# Separate and common cutoffs from even-length parity samples

Using only lengths 6,10,14,... over a whole suffix yields the same
period tests as using the odd lengths 5,9,13,... . No bounded-lookahead
claim is needed for recovering the suffix.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem scan_iff : Matches (reel s) P ↔ Stable s P := by
  constructor
  · intro h n
    let R := fun k i => 0<k ∧ reel s i k≠reel s (i+P) k
    have hh (k : Nat) : ∃ B, ∀ i, B≤i → ¬R k i := by
      by_cases hk : 0<k
      · obtain ⟨B,hb⟩ := h k hk
        exact ⟨B,fun i hi hx => hx.2 (hb i hi)⟩
      exact ⟨0,fun _ _ hx => hk hx.1⟩
    obtain ⟨B,hb⟩ := Blink.union R (List.range n) hh
    refine ⟨B,array.mpr ?_⟩
    intro a k hk hn
    rw [show B+P+a=B+a+P by omega]
    apply odd_iff.mp
    exact Classical.byContradiction (fun he =>
      hb k (List.mem_range.mpr (by omega)) (B+a) (by omega) ⟨hk,he⟩)
  intro h k hk
  obtain ⟨B,hb⟩ := h (4*k+1)
  refine ⟨B,?_⟩
  intro i hi
  obtain ⟨a,rfl⟩ := Nat.le.dest hi
  rw [show B+a+P=B+P+a by omega]
  exact odd_iff.mpr (array.mp hb a k hk (Nat.le_refl _))

theorem common : Equal s s T (T+P) ↔
    ∀ i, T≤i → ∀ k, 0<k → reel s i k=reel s (i+P) k := by
  rw [reel_iff]
  constructor
  · intro h i hi k hk
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    rw [show T+a+P=T+P+a by omega]
    exact h a k hk
  intro h a k hk
  rw [show T+P+a=T+a+P by omega]
  exact h (T+a) (by omega) k hk

theorem period (hs : Supply s) :
    (∃ T, ∀ i, T≤i → ∀ k, 0<k → reel s i k=reel s (i+P) k) ↔
      ∃ U v, HighwayFrom s U P v := by
  rw [←criterion (Bridge.supply.mp hs),metric]
  exact ⟨fun ⟨T,h⟩ => ⟨T,common.mpr h⟩,fun ⟨T,h⟩ => ⟨T,common.mp h⟩⟩

theorem standard (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Matches (reel s) 104 ∧ Catches (film s) a := by
  rw [scan_iff,catches]
  exact standard_follows hs hb a

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo
