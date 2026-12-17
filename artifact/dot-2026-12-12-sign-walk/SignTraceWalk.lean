import SignSkipExact

/-!
# Route-free coverage criteria

The unrestricted schedule test is equivalent to sublinear retention
without any assumptions on the source. Under positive stability one
may insist on arbitrarily late and long Sink→Source jumps, and on
avoiding every kept edge of a given optimal route.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def Dense (s : State) :=
  ∀ T K, ∃ L, ∀ b t, T≤b → b+L≤t →
    ∃ ys, Schedule s T b t ys ∧ K*(t-b-pay b ys)≤t-b

def Tagged (s : State) (P : Nat) :=
  ∀ T R A K, ∃ L, ∀ b t, T≤b → b+L≤t →
    ∃ ys, Pack s P R A b T t ys ∧ K*(t-b-pay b ys)≤t-b

theorem dense_iff : Dense s ↔ Slow s := by
  rw [slow_iff]
  constructor
  · intro h T K
    obtain ⟨L,hl⟩ := h T K
    refine ⟨L,?_⟩
    intro b t hb ht
    obtain ⟨ys,hy,hp⟩ := hl b t hb ht
    have hh := hy.price hb (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left K (by omega : bill s T b t≤t-b-pay b ys)) hp
  intro h T K
  obtain ⟨L,hl⟩ := h T K
  refine ⟨L,?_⟩
  intro b t hb ht
  obtain ⟨ys,hy,hp⟩ := equal_value s hb (by omega : b≤t)
  exact ⟨ys,hy.1,by rw [show t-b-pay b ys=bill s T b t by omega];exact hl b t hb ht⟩

theorem Covers.tagged (h : Covers s P) : Tagged s P := by
  intro T R A K
  obtain ⟨L,hl⟩ := h T R A K
  refine ⟨L,?_⟩
  intro b t hb ht
  obtain ⟨a,xs,ha,ha',hx,he⟩ := Price.attained s hb (by omega : T≤t)
  obtain ⟨ys,hy,_,_,hp⟩ := hl b t hb ht a xs ha ha' hx he
  exact ⟨ys,hy.widen ha (Nat.le_refl _),hp⟩

theorem Tagged.dense (h : Tagged s P) : Dense s := by
  intro T K
  obtain ⟨L,hl⟩ := h T 0 0 K
  refine ⟨L,?_⟩
  intro b t hb ht
  obtain ⟨ys,hy,hp⟩ := hl b t hb ht
  exact ⟨ys,hy.plain,hp⟩

theorem tagged_iff (h : Stable s P) (hp : 0<P) : Tagged s P ↔ Slow s :=
  ⟨fun he => dense_iff.mp he.dense,fun hh => (optimal h hp hh).tagged⟩

theorem covers_iff (h : Stable s P) (hp : 0<P) : Covers s P ↔ Slow s :=
  ⟨fun he => dense_iff.mp he.tagged.dense,optimal h hp⟩

theorem dense_burst : Dense s ↔ ¬Burst s := by
  rw [dense_iff,burst_iff]
  exact Classical.not_not.symm

theorem excluded {v : Point} (hh : HighwayFrom s T P v) (hp : 0<P) :
    ¬Dense s := fun he => Route.motion hh hp (dense_iff.mp he)

theorem charged_iff (hs : Supply s) (h : Stable s 104) (hb : Bridge104 s) :
    EventuallyStandard s ↔ ¬Tagged s 104 := by
  rw [tagged_iff h (by omega),←burst_iff]
  exact ⟨fun hh => ((standard_iff hs hb).mp hh).2,
    fun hh => (standard_iff hs hb).mpr ⟨h,hh⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
