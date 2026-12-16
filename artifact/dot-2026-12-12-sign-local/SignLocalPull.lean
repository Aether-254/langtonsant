import SignLocalCore

/-!
# A genuine period removes all horizon-dependent waiting

One common period Q>0 of the entire reset geometry lets us pull any
eventual per-horizon period P back to precisely that common start.
The subsequent physical period may have a later start.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

variable {s : State} {P Q T : Nat} {v : Point}

theorem pull (h : Stable s P) (hq : 0<Q) (he : Equal s s T (T+Q)) :
    Equal s s T (T+P) := by
  apply strips.mpr
  intro n
  apply at_start.mpr
  intro i d hi hd
  have hq' := fun k hk => at_start.mp (strips.mp he n) k d hk hd
  obtain ⟨V,hv⟩ := finite.mp h d
  have hl := Nat.le_mul_of_pos_left V hq
  apply (iterate hq' hi (Nat.dvd_mul_right Q V)).trans
  apply Iff.trans _ (iterate hq' (show T≤i+P by omega) (Nat.dvd_mul_right Q V)).symm
  rw [show i+P+Q*V=i+Q*V+P by omega]
  exact hv _ (by omega)

theorem inherit_period (h : Stable s P) (hq : 0<Q) (he : HighwayFrom s T Q v) :
    Equal s s T (T+P) := pull h hq (physical he)

theorem inherit_motion (hf : Delta.ActiveFinite s) (h : Stable s P) (hq : 0<Q)
    (he : HighwayFrom s T Q v) : ∃ U w, T≤U ∧ HighwayFrom s U P w :=
  motion hf (next (inherit_period h hq he))

theorem on_motion (hf : Delta.ActiveFinite s) (hq : 0<Q)
    (he : HighwayFrom s T Q v) : Stable s P ↔ ∃ U w, HighwayFrom s U P w := by
  constructor
  · intro h
    obtain ⟨U,w,_,hw⟩ := inherit_motion hf h hq he
    exact ⟨U,w,hw⟩
  exact fun ⟨_,_,hw⟩ => from_full (physical hw)

theorem no_motion (hf : FiniteSupport s.board) (h : Stable s P)
    (hn : ¬∃ U w, HighwayFrom s U P w) :
    ∀ T Q v, 0<Q → ¬HighwayFrom s T Q v :=
  fun _ _ _ hq he => hn ((on_motion (active hf) hq he).mp h)

end LangtonsAnt.SignTrace.Grid.Local
