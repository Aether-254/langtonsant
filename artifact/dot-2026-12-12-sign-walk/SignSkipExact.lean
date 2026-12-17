import SignSkipDivide

/-!
# Exact min-max balance and both attaining witnesses

Every optimizer gives a maximum-pay schedule, and conversely. The
clipped cost identity uses the actual starting query, which may precede
b for a crossing gap. No equality of positions at the cut is presumed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def Maximum (s : State) (T b t : Nat) (ys : List (Nat × Nat)) :=
  Schedule s T b t ys ∧ ∀ zs, Schedule s T b t zs → pay b zs≤pay b ys

theorem Schedule.cross (h : Schedule s T b t (y::ys)) (hi : y.1<b) :
    T≤y.1 ∧ y.1<b ∧ b<y.2 ∧
      ∃ xs, Trace s y.1 t xs ∧ xs.length+pay b (y::ys)=t-b ∧
        ∀ k, k∈xs ↔ b≤k ∧ k<t ∧ k∉slots b (y::ys) := by
  obtain ⟨ha,ht,hb,he⟩ := h.each y List.mem_cons_self
  obtain ⟨q,xs,hq,hq',hx,hl,hm⟩ := h.pack.tail.walk (by omega)
  have hu : q=y.2 := by omega
  subst q
  have hg := (jump (Nat.le_of_lt he.order) he.same).append hx
  rw [List.nil_append] at hg
  refine ⟨ha,hi,hb,xs,hg,?_,?_⟩
  · rw [pay_cons];omega
  intro k
  rw [hm,head h.pack]
  by_cases hv : k∈slots b ys
  · simp [hv]
  simp only [hv,not_false_eq_true,and_true,or_false]
  omega

theorem exact_from_route (ha : T≤a) (hb : a≤b) (ht : b≤t)
    (hx : Trace s a t xs) (hl : xs.length=bill s T b t) :
    ∃ ys, Maximum s T b t ys ∧ Avoids xs ys ∧
      xs.length+pay b ys=t-b ∧ (keep b xs).length=xs.length ∧
      ∀ k, k∈slots b ys ↔ b≤k ∧ k<t ∧ k∉xs := by
  obtain ⟨ys,hy,hh,hk,hm⟩ := decompose ha hb hx
  have hp := hy.price (Nat.le_trans ha hb) ht
  have he := keep_le b xs
  refine ⟨ys,⟨hy,?_⟩,hh,by omega,by omega,hm⟩
  intro zs hz
  have hv := hz.price (Nat.le_trans ha hb) ht
  omega

theorem equal_value (s : State) (ha : T≤b) (ht : b≤t) :
    ∃ ys, Maximum s T b t ys ∧ bill s T b t+pay b ys=t-b := by
  obtain ⟨a,xs,hp,hb,hx,hl⟩ := Price.attained s ha (Nat.le_trans ha ht)
  obtain ⟨ys,hy,_,he,_,_⟩ := exact_from_route hp hb ht hx hl
  exact ⟨ys,hy,by omega⟩

theorem maximum_iff (h : Schedule s T b t ys) (ha : T≤b) (ht : b≤t) :
    Maximum s T b t ys ↔ bill s T b t+pay b ys=t-b := by
  constructor
  · intro hm
    obtain ⟨zs,hz,hl⟩ := equal_value s ha ht
    have hh := hm.2 zs hz.1
    have hp := h.price ha ht
    omega
  intro he
  refine ⟨h,?_⟩
  intro zs hz
  have hh := hz.price ha ht
  omega

theorem exact_from_schedule (h : Maximum s T b t ys) (ha : T≤b) (ht : b≤t) :
    ∃ p xs, T≤p ∧ p≤b ∧ Trace s p t xs ∧ xs.length=bill s T b t ∧
      xs.length+pay b ys=t-b ∧ ∀ k, k∈xs ↔ b≤k ∧ k<t ∧ k∉slots b ys := by
  have he := (maximum_iff h.1 ha ht).mp h
  obtain ⟨p,xs,hp,hb,hx,hl,hm⟩ := h.1.realize ha ht
  exact ⟨p,xs,hp,hb,hx,by omega,hl,hm⟩

theorem horizon_zero (s : State) (ha : T≤b) :
    bill s T b b=0 ∧ Maximum s T b b [] ∧ ∀ ys, Schedule s T b b ys → ys=[] := by
  have hz := Price.zero s ha (Nat.le_refl _)
  have he : Schedule s T b b [] := ⟨ha,by simp,by simp⟩
  refine ⟨hz,(maximum_iff he ha (Nat.le_refl _)).mpr (by simp [hz,pay]),?_⟩
  rintro (_|⟨y,ys⟩) h
  · rfl
  obtain ⟨_,ht,hb,_⟩ := h.each y List.mem_cons_self
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
