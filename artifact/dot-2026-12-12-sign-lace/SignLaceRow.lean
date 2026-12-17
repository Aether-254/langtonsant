import SignTraceAge

/-!
# Rows of old returns ordered by their right endpoints

All intervals cross the same cut. Their terminal queries are listed
in increasing order. Starts are distinct, but may be scrambled.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral Bilateral.Active Age

variable {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}

structure Cord (s : State) (P T A n M : Nat) (x : Nat × Nat) : Prop where
  visit : Next s x.1 x.2
  start : T≤x.1
  old : x.1+A<n
  after : n<x.2
  before : x.2<n+M
  white : readColor s x.1=false
  black : readColor s x.2=true
  sink : Sink s P (x.1%P)
  source : Source s P (x.2%P)

structure Row (s : State) (P T A n M : Nat) (xs : List (Nat × Nat)) : Prop where
  order : xs.Pairwise (fun x y => x.2<y.2)
  each : ∀ x∈xs, Cord s P T A n M x

theorem unique_end {m : Nat} (h : Next s i j) (g : Next s i m) : j=m := by
  have ho := h.order
  have hh := g.order
  by_cases he : j<m
  · exact (g.clear j ho he h.same.symm).elim
  by_cases hu : m<j
  · exact (h.clear m hh hu g.same.symm).elim
  omega

theorem Cord.starts {a b : Nat} (h : Cord s P T A n M x)
    (g : Cord s P T A a b y) (he : x.2<y.2) : x.1≠y.1 := by
  intro hx
  have hv := h.visit
  rw [hx] at hv
  exact Nat.ne_of_lt he (unique_end hv g.visit)

theorem Cord.sites (h : Cord s P T A n M x) (g : Cord s P T A n M y)
    (he : x.2<y.2) : (run s x.1).pos≠(run s y.1).pos := by
  intro hx
  have ho := g.old
  have ht := h.after
  exact g.visit.clear x.2 (by omega) he (h.visit.same.symm.trans hx)

theorem Cord.ink (h : Cord s P T A n M x) (hi : i+A≥n) (ht : i≤n) :
    (run s i).board (run s x.1).pos=true := by
  have hu := h.old
  have hv := h.after
  have hh : Bridge.Span s i x.1 x.2 :=
    Bridge.span_iff.mpr ⟨h.visit,by omega,by omega,h.white⟩
  exact hh.ink

theorem Row.starts (h : Row s P T A n M xs) : (xs.map Prod.fst).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.order.imp_of_mem (fun hx hy => (h.each _ hx).starts (h.each _ hy))

theorem Row.sites (h : Row s P T A n M xs) :
    (xs.map (fun x => (run s x.1).pos)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.order.imp_of_mem (fun hx hy => (h.each _ hx).sites (h.each _ hy))

theorem Row.take (h : Row s P T A n M xs) (k : Nat) : Row s P T A n M (xs.take k) :=
  ⟨h.order.take,fun x hx => h.each x (List.mem_of_mem_take hx)⟩

theorem Row.select (h : Row s P T A n M xs) (f : Nat × Nat → Bool) :
    Row s P T A n M (xs.filter f) :=
  ⟨h.order.filter f,fun x hx => h.each x (List.mem_filter.mp hx).1⟩

theorem Cord.wider (h : Cord s P T A n M x) {a b d : Nat} (ha : x.1+a<b)
    (hb : b≤n) (hd : n+M≤b+d) : Cord s P T a b d x := by
  have h₁ := h.after
  have h₂ := h.before
  exact ⟨h.visit,h.start,ha,by omega,by omega,h.white,h.black,h.sink,h.source⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
