import SignEdgeMotion

/-!
# Transporting complete crossings to consecutive directed edges

Within each side we first select a common offset, incoming or outgoing.
This prevents two adjacent right endpoints from collapsing. The two
sides may use different offsets; the extra unit of margin covers this.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit.Interlace Limit.Interlace.Labels

variable {s z : State} {P T U V i j a b d n m k : Nat}

variable {A B H G D M : Nat} {xs ys : List (Nat × Nat)}
  {x y : Nat × Nat} {u v : Bool}

def mode (s : State) (x : Nat × Nat) := decide ((run s x.1).dir=(run s x.2).dir)

def trim (u : Bool) (x : Nat × Nat) : Nat × Nat :=
  if u then (x.1-1,x.2-1) else x

theorem bit (u : Bool) (x : Nat × Nat) :
    (trim u x).1≤x.1 ∧ x.1≤(trim u x).1+1 ∧
    (trim u x).2≤x.2 ∧ x.2≤(trim u x).2+1 := by
  cases u <;> simp [trim] <;> omega

theorem place (hv : Next s x.1 x.2) (hi : 0<x.1) (hu : mode s x=u) :
    Again s (trim u x).1 (trim u x).2 := by
  cases u with
  | false =>
    apply (following hv).mpr
    exact of_decide_eq_false hu
  | true =>
    apply (previous hv hi).mpr
    exact of_decide_eq_true hu

theorem trim_order (h : Row s P T A n M xs) (u : Bool) :
    (xs.map (trim u)).Pairwise (fun x y => x.2<y.2) := by
  rw [List.pairwise_map]
  apply h.order.imp_of_mem
  intro x y hx _ he
  have ht := (h.each x hx).after
  cases u <;> simp [trim] <;> omega

structure Net (s : State) (T A H G n M k : Nat) (xs ys : List (Nat × Nat)) : Prop where
  count₁ : xs.length=k
  count₂ : ys.length=k
  ordered : (xs++ys).Pairwise (fun x y => x.2<y.2)
  each : ∀ x∈xs++ys, T≤x.1 ∧ x.1+A<n ∧ n<x.2 ∧ x.2<n+M ∧ Again s x.1 x.2
  separated : ∀ x∈xs, ∀ y∈ys, x.1+H<y.1 ∧ x.2+G<y.2

theorem trim_cross
    (h : Mesh s P (T+1) (A+1) (H+1) G n M k xs ys)
    (hx : x∈xs.map (trim u)) (hy : y∈ys.map (trim v)) :
    x.1+H<y.1 ∧ x.2+G<y.2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  have := h.cross ha hb
  have := bit u a
  have := bit v b
  omega

theorem trim_each (h : Cord s P (T+1) (A+1) n M x) (hu : mode s x=u) :
    T≤(trim u x).1 ∧ (trim u x).1+A<n-1 ∧
    n-1<(trim u x).2 ∧ (trim u x).2<n-1+(M+1) ∧
    Again s (trim u x).1 (trim u x).2 := by
  have hh := bit u x
  have := h.start
  have := h.old
  have := h.after
  have := h.before
  exact ⟨by omega,by omega,by omega,by omega,place h.visit (by omega) hu⟩

theorem transport (h : Painted s P (T+1) (A+1) (H+1) G n M k (mode s) u v xs ys) :
    Net s T A H G (n-1) (2*M+G+1) k (xs.map (trim u)) (ys.map (trim v)) := by
  refine ⟨by rw [List.length_map,h.count₁],by rw [List.length_map,h.count₂],
    List.pairwise_append.mpr ⟨trim_order h.left u,trim_order h.right v,?_⟩,?_,?_⟩
  · intro a ha b hb
    have := (trim_cross h.toMesh ha hb).2
    omega
  · intro a ha
    rcases List.mem_append.mp ha with hh|hh
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
      exact trim_each (h.toMesh.common.each x (List.mem_append.mpr (.inl hx))) (h.first x hx)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
    exact trim_each (h.toMesh.common.each y (List.mem_append.mpr (.inr hy))) (h.second y hy)
  exact fun _ hx _ hy => trim_cross h.toMesh hx hy

end LangtonsAnt.SignTrace.Grid.Local.Edge
