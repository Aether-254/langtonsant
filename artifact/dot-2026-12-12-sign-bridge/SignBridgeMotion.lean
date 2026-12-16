import SignBridgeTime

/-!
# Exact complementary tests

Under finite supply no motion is equivalent to arbitrarily wide
black brackets at *every* sufficiently late cut. Every fixed lower
bound T on the earlier visit can be used throughout these tests.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

theorem monotone (h : Soon s N) (hk : N≤k) : Soon s k := by
  intro p hp
  obtain ⟨i,hi,he⟩ := visit_iff.mp (h p hp)
  exact visit_iff.mpr ⟨_,by omega,he⟩

theorem symmetric (hs : Supply s) (T : Nat) :
    ¬Moves s ↔ ∀ R, ∃ B, ∀ n, B≤n → Wide s T R R n := by
  refine ⟨fun hm R => wide_late hs hm T R R,?_⟩
  intro h hm
  obtain ⟨R,hr⟩ := (temporal s).mpr ⟨hs,hm⟩
  obtain ⟨B,hb⟩ := h R
  obtain ⟨n,hn,hh⟩ := hr B
  apply narrow (show R≤n+R by omega) _ T (hb _ (by omega))
  rw [Nat.add_sub_cancel]
  exact monotone hh (by omega)

theorem spatial_at (hs : Supply s) (T : Nat) :
    ¬Moves s ↔ ∀ R, ∃ B, ∀ n, B≤n → Far s T R n := by
  refine ⟨fun hm => outside hs hm T,?_⟩
  intro h hm
  obtain ⟨R,V,hv⟩ := inside hs hm
  obtain ⟨B,hb⟩ := h R
  exact hv T (max V B) (by omega) (hb _ (by omega))

theorem shifted_iff (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    Moves s ↔ ∃ U v, HighwayFrom s U P v := by
  constructor
  · rintro ⟨_,_,_,hq,_,hh⟩
    exact (on_motion (supply.mp hs) hq hh).mp h
  rintro ⟨U,v,hh⟩
  exact ⟨U,P,v,hp,hh.drift_ne_zero hp,hh⟩

theorem moving_windows (hs : Supply s) (h : Stable s P) (hp : 0<P) (T : Nat) :
    (¬∃ U v, HighwayFrom s U P v) ↔ ∀ R, ∃ B, ∀ n, B≤n → Wide s T R R n :=
  (not_congr (shifted_iff hs h hp).symm).trans (symmetric hs T)

end LangtonsAnt.SignTrace.Grid.Local.Bridge
