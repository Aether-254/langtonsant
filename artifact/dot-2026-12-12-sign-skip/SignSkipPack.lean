import SignTracePace

/-!
# Packing disjoint intervals of individual consecutive visits

Lists are ordered from earlier to later. A pair (i,j) accounts for
the half-open interval of edge indices [i,j). At a cut b it pays only
for [max b i,j); a retained edge cannot be charged to a skipped gap.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

structure Jump (s : State) (P R A : Nat) (y : Nat × Nat) : Prop where
  visit : Next s y.1 y.2
  start : R≤y.1
  long : A<y.2-y.1
  sink : Sink s P (y.1%P)
  source : Source s P (y.2%P)

structure Pack (s : State) (P R A b a t : Nat) (ys : List (Nat × Nat)) : Prop where
  ordered : a≤t
  apart : ys.Pairwise (fun x y => x.2≤y.1)
  each : ∀ y∈ys, a≤y.1 ∧ y.2≤t ∧ b<y.2 ∧ Jump s P R A y

def Avoids (xs : List Nat) (ys : List (Nat × Nat)) :=
  ∀ y∈ys, ∀ x∈xs, x<y.1 ∨ y.2≤x

def pay (b : Nat) (ys : List (Nat × Nat)) :=
  (ys.map (fun y => y.2-max b y.1)).sum

theorem skip_nil (h : a≤t) : Pack s P R A b a t [] :=
  ⟨h,by simp,by simp⟩

theorem pay_cons (b : Nat) (y : Nat × Nat) (ys : List (Nat × Nat)) :
    pay b (y::ys) = y.2-max b y.1 + pay b ys := by
  simp [pay]

theorem pay_append (b : Nat) (ys zs : List (Nat × Nat)) :
    pay b (ys++zs)=pay b ys+pay b zs := by
  simp [pay,List.sum_append]

theorem Pack.widen (h : Pack s P R A b a t ys) (hl : i≤a) (hr : t≤j) :
    Pack s P R A b i j ys := by
  have := h.ordered
  refine ⟨by omega,h.apart,?_⟩
  intro y hy
  obtain ⟨ha,ht,he,hj⟩ := h.each y hy
  exact ⟨by omega,by omega,he,hj⟩

theorem Pack.relax (h : Pack s P R A b a t ys) (hl : n≤A) :
    Pack s P R n b a t ys := by
  refine ⟨h.ordered,h.apart,?_⟩
  intro y hy
  obtain ⟨ha,ht,he,hj⟩ := h.each y hy
  exact ⟨ha,ht,he,hj.visit,hj.start,Nat.lt_of_le_of_lt hl hj.long,hj.sink,hj.source⟩

theorem Pack.prepend (h : Pack s P R A b y.2 t ys)
    (hl : a≤y.1) (hc : b<y.2) (hj : Jump s P R A y) :
    Pack s P R A b a t (y::ys) := by
  have ho := hj.visit.order
  have ht := h.ordered
  refine ⟨by omega,List.pairwise_cons.mpr ⟨fun x hx => (h.each x hx).1,h.apart⟩,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hm
  · exact ⟨hl,ht,hc,hj⟩
  obtain ⟨ha,ht',he,hx'⟩ := h.each x hm
  exact ⟨by omega,ht',he,hx'⟩

theorem Pack.append (h : Pack s P R A b a i ys) (g : Pack s P R A b j t zs) (he : i≤j) :
    Pack s P R A b a t (ys++zs) := by
  have h₁ := h.ordered
  have h₂ := g.ordered
  refine ⟨by omega,List.pairwise_append.mpr ⟨h.apart,g.apart,?_⟩,?_⟩
  · intro x hx y hy
    exact Nat.le_trans (h.each x hx).2.1 (Nat.le_trans he (g.each y hy).1)
  intro x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact (h.widen (Nat.le_refl _) (by omega : i≤t)).each x hm
  exact (g.widen (by omega : a≤j) (Nat.le_refl _)).each x hm

theorem Pack.tail (h : Pack s P R A b a t (y::ys)) : Pack s P R A b y.2 t ys := by
  obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h.apart
  refine ⟨(h.each y List.mem_cons_self).2.1,ht,?_⟩
  intro x hx
  exact ⟨hh x hx,(h.each x (List.mem_cons_of_mem _ hx)).2⟩

theorem Pack.capacity (h : Pack s P R A b a t ys) : pay b ys≤t-max b a := by
  induction ys generalizing a with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    obtain ⟨ha,ht,he,hj⟩ := h.each y List.mem_cons_self
    have hh := hj.visit.order
    have hi := ih h.tail
    rw [pay_cons]
    omega

theorem Pack.full (h : Pack s P R A b a t ys) (hc : b≤a) :
    A*ys.length≤pay b ys := by
  induction ys generalizing a with
  | nil => rw [List.length_nil,Nat.mul_zero];exact Nat.zero_le _
  | cons y ys ih =>
    obtain ⟨ha,_,he,hj⟩ := h.each y List.mem_cons_self
    have hh := hj.long
    have hi := ih h.tail (Nat.le_of_lt he)
    rw [pay_cons,List.length_cons,Nat.mul_succ]
    omega

theorem Pack.count (h : Pack s P R A b a t ys) :
    A*ys.length≤pay b ys+A := by
  cases ys with
  | nil => rw [List.length_nil,Nat.mul_zero];exact Nat.zero_le _
  | cons y ys =>
    have hu := h.tail.full (Nat.le_of_lt (h.each y List.mem_cons_self).2.2.1)
    rw [pay_cons,List.length_cons,Nat.mul_succ]
    omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
