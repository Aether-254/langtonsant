import SignPriceHorizon

/-!
# Actual minimum bills and dual burst certificates

The lower certificate supplied for each burst may depend on the
whole interval. By contrast, the optimizing bill is a single sequence
per (T,b), computed without looking ahead, for all endpoints.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

theorem light_iff (hb : T≤b) (hi : T≤i) (K m : Nat) :
    Light s T b i K m ↔ K*bill s T b i≤i-b+m := by
  constructor
  · rintro ⟨_,_,ha,he,hx,hk⟩
    exact Nat.le_trans (Nat.mul_le_mul_left K (least ha he hx)) hk
  intro hk
  obtain ⟨a,xs,ha,he,hx,hl⟩ := attained s hb hi
  exact ⟨a,xs,ha,he,hx,by rwa [hl]⟩

theorem slow_iff : Slow s ↔ ∀ T K, ∃ L, ∀ b t, T≤b → b+L≤t →
    K*bill s T b t≤t-b := by
  constructor
  · intro h T K
    obtain ⟨L,hl⟩ := h T K
    exact ⟨L,fun b t hb ht =>
      (light_iff hb (by omega : T≤t) K 0).mp (hl b t hb ht)⟩
  intro h T K
  obtain ⟨L,hl⟩ := h T K
  exact ⟨L,fun b t hb ht =>
    (light_iff hb (by omega : T≤t) K 0).mpr (hl b t hb ht)⟩

theorem burst_price : Burst s ↔
    ∃ T K, 0<K ∧ ∀ L, ∃ b t, T≤b ∧ b+L≤t ∧ t-b<K*bill s T b t := by
  constructor
  · rintro ⟨T,K,hk,h⟩
    refine ⟨T,K,hk,?_⟩
    intro L
    obtain ⟨b,t,hb,ht,he⟩ := h L
    obtain ⟨ha,hh,hx⟩ := route s hb (by omega : T≤t)
    exact ⟨b,t,hb,ht,he _ _ ha hh hx⟩
  rintro ⟨T,K,hk,h⟩
  refine ⟨T,K,hk,?_⟩
  intro L
  obtain ⟨b,t,hb,ht,he⟩ := h L
  exact ⟨b,t,hb,ht,fun _ _ ha hh hx =>
    Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left K (least ha hh hx))⟩

theorem burst_dual : Burst s ↔
    ∃ T K, 0<K ∧ ∀ L, ∃ b t u, T≤b ∧ b+L≤t ∧ Valid s T b t u ∧ t-b<K*u t := by
  rw [burst_price]
  constructor
  · rintro ⟨T,K,hk,h⟩
    refine ⟨T,K,hk,?_⟩
    intro L
    obtain ⟨b,t,hb,ht,he⟩ := h L
    exact ⟨b,t,_,hb,ht,valid s T b t,he⟩
  rintro ⟨T,K,hk,h⟩
  refine ⟨T,K,hk,?_⟩
  intro L
  obtain ⟨b,t,u,hb,ht,hu,he⟩ := h L
  exact ⟨b,t,hb,ht,Nat.lt_of_lt_of_le he
    (Nat.mul_le_mul_left K (greatest hb (by omega : T≤t) (Nat.le_refl _) hu))⟩

theorem low (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (hu : Age.Unlimited s) (T K : Nat) :
    ∃ L, ∀ b t, T≤b → b+L≤t → ∀ u, Valid s T b t u → K*u t≤t-b := by
  obtain ⟨L,hl⟩ := slow_iff.mp (free hs h hp hu) T K
  refine ⟨L,?_⟩
  intro b t hb ht u he
  exact Nat.le_trans (Nat.mul_le_mul_left K
    (greatest hb (by omega : T≤t) (Nat.le_refl _) he)) (hl b t hb ht)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
