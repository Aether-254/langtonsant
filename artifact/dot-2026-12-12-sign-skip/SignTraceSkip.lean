import SignSkipSlots

/-!
# Almost all elapsed time of any minimizing route is in long jumps

A single cutoff works for every continuation b→t after the specified
earliest available start T. The disjoint packing itself may depend on
the optimizer, b and t. Only the part of each gap inside [b,t) counts.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def Covers (s : State) (P : Nat) :=
  ∀ T R A K, ∃ L, ∀ b t, T≤b → b+L≤t →
    ∀ a xs, T≤a → a≤b → Trace s a t xs → xs.length=bill s T b t →
      Flood s P R A K b a t xs

theorem optimal (h : Stable s P) (hp : 0<P) (hs : Slow s) : Covers s P := by
  obtain ⟨W,hw⟩ := all_short h hp
  intro T R A K
  obtain ⟨M,hm⟩ := hw R A K
  obtain ⟨N,hn⟩ := slow_iff.mp hs T (3*K*(W+1))
  refine ⟨max M N,?_⟩
  intro b t hb ht a xs _ ha hx hl
  exact hm b t a xs ha (by omega) hx (by rw [hl];exact hn b t hb (by omega))

theorem Covers.ticketed (h : Covers s P) (T R A K : Nat) :
    ∃ L, ∀ b t, T≤b → b+L≤t →
      Flood s P R A K b (Price.ticket s T b t).root t (Price.ticket s T b t).kept := by
  obtain ⟨L,hl⟩ := h T R A K
  refine ⟨L,?_⟩
  intro b t hb ht
  obtain ⟨ha,ha',hx⟩ := route s hb (by omega : T≤t)
  exact hl _ _ hb ht _ _ ha ha' hx rfl

theorem supplied (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (hu : Age.Unlimited s) : Covers s P :=
  optimal h hp (free hs h hp hu)

theorem divergent (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (hu : Age.Unlimited s) (T R A K : Nat) :
    ∃ L, ∀ b t, T≤b → b+L≤t →
      ∃ ys, Pack s P R A b (Price.ticket s T b t).root t ys ∧
        (slots b ys).Nodup ∧ K*(t-b-(slots b ys).length)≤t-b ∧
        ∀ i∈slots b ys, b≤i ∧ i<t ∧ i∉(Price.ticket s T b t).kept ∧
          ∃ y∈ys, y.1≤i ∧ i<y.2 := by
  obtain ⟨L,hl⟩ := (supplied hs h hp hu).ticketed T R A K
  exact ⟨L,fun b t hb ht => (hl b t hb ht).certified⟩

theorem standard_or (hs : Supply s) (h : Stable s 104) (hb : Bridge104 s) :
    EventuallyStandard s ∨ Covers s 104 := by
  by_cases he : EventuallyStandard s
  · exact .inl he
  exact .inr (supplied hs h (by omega) (fun z hz hu => he (hb h ⟨z,hz,hu⟩)))

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
