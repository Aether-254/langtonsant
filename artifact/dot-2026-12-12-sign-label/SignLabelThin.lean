import SignLabelMany

/-!
# Label-homogeneous subgrids

Select each side independently, preserving the order of terminal
queries. The two labels need not be equal or distinct.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

structure Painted (s : State) (P T A H G n M k : Nat)
    (f : Nat × Nat → α) (u v : α) (xs ys : List (Nat × Nat)) : Prop
    extends Mesh s P T A H G n M k xs ys where
  first : ∀ x∈xs, f x=u
  second : ∀ y∈ys, f y=v

theorem thin (h : Mesh s P T A H G n M (k*L.length+1) xs ys)
    (hf : ∀ x, f x∈L) :
    ∃ p∈cart L L, ∃ as bs, Painted s P T A H G n M (k+1) f p.1 p.2 as bs := by
  classical
  obtain ⟨u,hu,hl⟩ := abundant (xs:=xs) (fun x _ => hf x)
    (show k*L.length<xs.length by rw [h.count₁];omega)
  obtain ⟨v,hv,hr⟩ := abundant (xs:=ys) (fun x _ => hf x)
    (show k*L.length<ys.length by rw [h.count₂];omega)
  refine ⟨(u,v),entry hu hv,(select f u xs).take (k+1),(select f v ys).take (k+1),
    ⟨(h.left.select _).take _,(h.right.select _).take _,?_,?_,?_⟩,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left hl]
  · rw [List.length_take,Nat.min_eq_left hr]
  · intro x hx y hy
    exact h.separated _ (List.mem_filter.mp (List.mem_of_mem_take hx)).1 _
      (List.mem_filter.mp (List.mem_of_mem_take hy)).1
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  intro y hy
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hy)).2

theorem Painted.reduce (h : Painted s P T A H G n M k f u v xs ys) (hr : r≤k) :
    Painted s P T A H G n M r f u v (xs.take r) (ys.take r) := by
  refine ⟨⟨h.left.take r,h.right.take r,?_,?_,?_⟩,?_,?_⟩
  · rw [List.length_take,h.count₁,Nat.min_eq_left hr]
  · rw [List.length_take,h.count₂,Nat.min_eq_left hr]
  · exact fun _ hx _ hy => h.separated _ (List.mem_of_mem_take hx) _
      (List.mem_of_mem_take hy)
  · exact fun _ hx => h.first _ (List.mem_of_mem_take hx)
  exact fun _ hy => h.second _ (List.mem_of_mem_take hy)

theorem weaken_row {a b d l : Nat}
    (h : Row s P T A n M xs) (ht : a≤T) (ha : b≤A) (he : d=n) (hl : M≤l) :
    Row s P a b d l xs := by
  subst d
  refine ⟨h.order,?_⟩
  intro x hx
  have hh := h.each x hx
  have hv := hh.old
  have hu := hh.before
  exact ⟨hh.visit,Nat.le_trans ht hh.start,by omega,hh.after,by omega,
    hh.white,hh.black,hh.sink,hh.source⟩

theorem Painted.shrink {T' A' H' G' : Nat}
    (h : Painted s P T A H G n M k f u v xs ys)
    (ht : T'≤T) (ha : A'≤A) (hh : H'≤H) (hg : G'≤G) :
    Painted s P T' A' H' G' n (M+G-G') k f u v xs ys := by
  refine ⟨⟨weaken_row h.left ht (by omega) rfl (by omega),
    weaken_row h.right ht (by omega) (by omega) (by omega),h.count₁,h.count₂,?_⟩,
    h.first,h.second⟩
  intro x hx y hy
  have := h.separated x hx y hy
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
