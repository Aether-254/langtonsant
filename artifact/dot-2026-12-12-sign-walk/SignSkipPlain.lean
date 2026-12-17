import SignSkipWalk

/-!
# Unfiltered schedules, with no dynamical hypotheses

The auxiliary parameter P=0 makes both phase predicates vacuous.
This is only a specialization of the packing data structure.
It does not ask for, or use, a zero-period dynamical certificate.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

structure Schedule (s : State) (a b t : Nat) (ys : List (Nat × Nat)) : Prop where
  ordered : a≤t
  apart : ys.Pairwise (fun x y => x.2≤y.1)
  each : ∀ y∈ys, a≤y.1 ∧ y.2≤t ∧ b<y.2 ∧ Next s y.1 y.2

theorem no_line (s : State) (r d : Nat) : ¬Line s 0 r d := fun h => Nat.not_lt_zero _ h.1

theorem vacant (s : State) : Ready s 0 0 0 0 0 0 := by
  refine ⟨⟨?_,?_,?_⟩,Nat.le_refl _,Nat.le_refl _,?_⟩
  · exact fun r d h => (no_line s r d h).elim
  · exact fun i d _ h => (no_line s _ d h).elim
  · intro i d _ hd he;omega
  intro i j _ _ hn _
  simpa using hn

theorem Schedule.pack (h : Schedule s a b t ys) : Pack s 0 0 0 b a t ys := by
  refine ⟨h.ordered,h.apart,?_⟩
  intro y hy
  obtain ⟨ha,ht,hb,hv⟩ := h.each y hy
  have ho := hv.order
  refine ⟨ha,ht,hb,hv,Nat.zero_le _,by omega,?_,?_⟩
  · rintro _ ⟨d,hd,_⟩;exact no_line s _ d hd
  rintro _ ⟨d,hd,_⟩;exact no_line s _ d hd

theorem Pack.plain (h : Pack s P R A b a t ys) : Schedule s a b t ys := by
  refine ⟨h.ordered,h.apart,?_⟩
  intro y hy
  obtain ⟨ha,ht,hb,hv⟩ := h.each y hy
  exact ⟨ha,ht,hb,hv.visit⟩

theorem Schedule.realize (h : Schedule s a b t ys) (ha : a≤b) (ht : b≤t) :
    ∃ p xs, a≤p ∧ p≤b ∧ Trace s p t xs ∧ xs.length+pay b ys=t-b ∧
      ∀ k, k∈xs ↔ b≤k ∧ k<t ∧ k∉slots b ys := h.pack.realize ha ht

theorem Schedule.price (h : Schedule s a b t ys) (ha : a≤b) (ht : b≤t) :
    bill s a b t+pay b ys≤t-b := h.pack.price ha ht

theorem whole_wait (b : Nat) (ha : a≤t) (he : site s a=site s t) :
    ∃ ys, Pack s 0 0 0 b a t ys ∧ pay b ys=t-max b a ∧
      ∀ k, k∈slots b ys ↔ max b a≤k ∧ k<t := by
  obtain ⟨ys,hy,hp⟩ := (vacant s).cover b (Nat.zero_le a) ha he
  rw [Nat.zero_mul,Nat.add_zero] at hp
  have hh := Nat.le_antisymm hy.capacity hp
  refine ⟨ys,hy,hh,?_⟩
  intro k
  refine ⟨hy.indices,?_⟩
  rintro ⟨hk,ht⟩
  obtain ⟨_,xs,_,_,_,hl,hm⟩ := hy.walk (by omega)
  have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
  apply Classical.byContradiction
  intro hn
  have hu : k∈xs := (hm k).mpr ⟨hk,ht,hn⟩
  simp [hx] at hu

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
