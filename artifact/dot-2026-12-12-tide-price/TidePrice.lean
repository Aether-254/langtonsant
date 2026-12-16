import BuoyExact
import KitePrice

/-!
# A sharp (noncomputable) threshold for standard completions

All three price conventions agree on *availability* for a fixed
prefix. Equality to the elementary read price means exactly that
the canonical minimum model of that prefix is already standard.
-/
namespace LangtonsAnt.Pigment.Tide
open Strata Chronicle
set_option maxHeartbeats 770000
variable {x y : Stream} {n m c d : Nat}

noncomputable def least (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ r, P r then Classical.choose (exists_first_nat P h) else 0

theorem cutoff {P : Nat → Prop} (h : ∃ r, P r)
    (u : ∀ {r s}, P r → r≤s → P s) : P c ↔ least P≤c := by
  have w := Classical.choose_spec (exists_first_nat P h)
  rw [least,dite_eq_left h]
  exact ⟨fun a => Nat.le_of_not_lt fun b => w.2 _ b a, u w.1⟩

def Available (x : Stream) (n c : Nat) := ∃ y, Good (Cap c) y ∧ Near y x n

noncomputable def mu (x : Stream) (n : Nat) := least (Available x n)

theorem physical (a : Cap c x) : Physical x := by
  obtain ⟨f,_,u⟩ := a
  exact ⟨f.toState,u⟩

theorem available (a : Physical x) : Available x n c ↔ mu x n≤c := by
  apply cutoff
  · obtain ⟨y,h,q⟩ := Kite.any_price (N:=n) a (Nat.le_refl _)
    exact ⟨_,y,⟨h.1.1,h.2⟩,q⟩
  rintro _ _ ⟨y,u,p⟩ l
  exact ⟨y,⟨increase l u.1,u.2⟩,p⟩

theorem minimal (a : Physical x) :
    (∃ y, Good (Minimal c) y ∧ Near y x n) ↔ mu x n≤c := by
  rw [←available a]
  constructor
  · rintro ⟨y,u,p⟩
    exact ⟨y,⟨u.1.1,u.2⟩,p⟩
  rintro ⟨y,u,p⟩
  obtain ⟨z,h,e⟩ := Buoy.dense c y u n
  exact ⟨z,h,e.trans p⟩

theorem exact_count (a : Physical x) :
    (∃ y, Good (Exact c) y ∧ Near y x n) ↔ mu x n≤c := by
  constructor
  · rintro ⟨y,u,p⟩
    exact (available a).mp ⟨y,⟨Buoy.at_most u.1,u.2⟩,p⟩
  intro h
  obtain ⟨y,u,p⟩ := (minimal a).mpr h
  exact ⟨y,⟨Buoy.present u.1,u.2⟩,p⟩

theorem attained (a : Physical x) (n : Nat) :
    ∃ y, Good (Minimal (mu x n)) y ∧ Near y x n :=
  (minimal a).mpr (Nat.le_refl _)

theorem mono (a : Physical x) (l : n≤m) : mu x n≤mu x m := by
  obtain ⟨y,u,p⟩ := attained a m
  exact (minimal a).mp ⟨y,u,p.short l⟩

theorem near_mu (h : Near x y n) : mu x n=mu y n := by
  have v : Available x n=Available y n := by
    funext c
    apply propext
    exact ⟨fun ⟨z,u,p⟩ => ⟨z,u,p.trans h⟩,fun ⟨z,u,p⟩ => ⟨z,u,p.trans h.symm⟩⟩
  rw [mu,mu,v]

theorem bounds (a : Physical x) (n : Nat) :
    price x n≤mu x n ∧ mu x n≤price x n+3 := by
  obtain ⟨y,u,p⟩ := attained a n
  exact ⟨(local_cap.mpr ⟨y,u.1.1,p⟩).realize.2.1,
    (minimal a).mp (Kite.any_price a (Nat.le_refl _))⟩

theorem free (a : Physical x) (n : Nat) :
    mu x n=price x n ↔ EventuallyStandard (board x n).toState := by
  have l := Graft.words (N:=n) a (Nat.le_refl _)
  constructor
  · intro b
    obtain ⟨y,u,p⟩ := (available a).mpr (Nat.le_of_eq b)
    have v := u.2
    rw [lock_all l (Nat.le_refl _) u.1 p] at v
    exact standard_trace.mp v
  intro b
  have h : Available x n (price x n) :=
    ⟨trace (board x n),⟨⟨_,Nat.le_refl _,rfl⟩,standard_trace.mpr b⟩,l.realize.1⟩
  exact Nat.le_antisymm ((available a).mp h) (bounds a n).1

#print axioms available
#print axioms minimal
#print axioms exact_count
#print axioms attained
#print axioms mono
#print axioms near_mu
#print axioms bounds
#print axioms free
end LangtonsAnt.Pigment.Tide
