import SignTraceSkip

/-!
# Realizing a route from the packing alone

The first skipped interval may cross b. Start at its left endpoint
in that case. Otherwise start at b. Retain precisely the complement
of the credited indices within [b,t), in increasing physical order.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

theorem head (h : Pack s P R A b a t (y::ys)) (k : Nat) :
    k∈slots b (y::ys) ↔ (max b y.1≤k ∧ k<y.2) ∨ k∈slots b ys := by
  obtain ⟨_,_,he,hj⟩ := h.each _ List.mem_cons_self
  have ho := hj.visit.order
  rw [slots,List.flatMap_cons,List.mem_append,stamps,
    Nat.add_sub_cancel' (by omega : max b y.1≤y.2)]
  rfl

theorem Pack.walk (h : Pack s P R A b a t ys) (ht : b≤t) :
    ∃ p xs, a≤p ∧ p≤max b a ∧ Trace s p t xs ∧
      xs.length+pay b ys=t-max b a ∧
      ∀ k, k∈xs ↔ max b a≤k ∧ k<t ∧ k∉slots b ys := by
  have ha := h.ordered
  induction ys generalizing a with
  | nil =>
    have he : max b a≤t := by omega
    refine ⟨max b a,_,by omega,Nat.le_refl _,between s he,?_,?_⟩
    · rw [size];rfl
    intro k
    rw [stamps,Nat.add_sub_cancel' he]
    simp [slots]
  | cons y ys ih =>
    obtain ⟨hi,hj,hb,hv⟩ := h.each y List.mem_cons_self
    have ho := hv.visit.order
    obtain ⟨q,xs,hq,hq',hx,hl,hm⟩ := ih h.tail hj
    have he : q=y.2 := by omega
    subst q
    let p := min (max b a) y.1
    have hp : p≤y.1 := by unfold p;omega
    have hu := (between s hp).append (jump (Nat.le_of_lt ho) hv.visit.same)
    rw [List.append_nil] at hu
    refine ⟨p,_,by unfold p;omega,by unfold p;omega,hu.append hx,?_,?_⟩
    · rw [List.length_append,size,pay_cons]
      unfold p
      omega
    intro k
    rw [List.mem_append,stamps,Nat.add_sub_cancel' hp,hm,head h]
    have hw : k∈slots b ys → max b y.2≤k ∧ k<t := fun hh => h.tail.indices hh
    unfold p
    by_cases hz : k∈slots b ys
    · have hu' := hw hz
      simp only [hz,not_true_eq_false,and_false,or_true]
      exact ⟨fun hh => hh.elim (fun he => (Nat.not_le_of_lt he.2) (by omega)) id,False.elim⟩
    simp only [hz,not_false_eq_true,and_true,or_false]
    omega

theorem Pack.realize (h : Pack s P R A b a t ys) (ha : a≤b) (ht : b≤t) :
    ∃ p xs, a≤p ∧ p≤b ∧ Trace s p t xs ∧ xs.length+pay b ys=t-b ∧
      ∀ k, k∈xs ↔ b≤k ∧ k<t ∧ k∉slots b ys := by
  simpa only [Nat.max_eq_left ha] using h.walk ht

theorem Pack.price (h : Pack s P R A b a t ys) (ha : a≤b) (ht : b≤t) :
    bill s a b t+pay b ys≤t-b := by
  obtain ⟨_,_,hp,hp',hx,hl,_⟩ := h.realize ha ht
  have he := Price.least hp hp' hx
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
