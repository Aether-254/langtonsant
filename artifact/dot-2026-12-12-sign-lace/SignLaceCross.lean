import SignLaceSelect

/-!
# Cofinal complete bipartite crossings

Each side has exactly k cords. Endpoints in the two terminal windows
are ordered by query time. The separation of the two sets of starts
is a consequence of the minimizing threshold, not an assumption about
the internal order of either set of starts.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral Bilateral.Active Age

variable {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}

structure Mesh (s : State) (P T A H G n M k : Nat)
    (xs ys : List (Nat × Nat)) : Prop where
  left : Row s P T (A+M+G) n M xs
  right : Row s P T (A+M+G) (n+M+G) M ys
  count₁ : xs.length=k
  count₂ : ys.length=k
  separated : ∀ x∈xs, ∀ y∈ys, x.1+H<y.1

theorem build (h : FrequentOld s P D) (T A H G B : Nat) (hk : 0<k) :
    ∃ n xs ys, B≤n ∧ Mesh s P T A H G n ((2*k-1+H)*D) k xs ys := by
  let m := 2*k-1+H
  let w := m*D
  have hm : k≤m := by unfold m;omega
  obtain ⟨V,hv⟩ := rows h T (A+w+G) m
  let Z := max V B
  have hz : V≤Z := Nat.le_max_left _ _
  obtain ⟨us,hu,hl⟩ := hv Z hz
  obtain ⟨c,hc⟩ := threshold (Nat.le_refl Z) hu (show k≤us.length by omega)
  obtain ⟨n,xs,hn,hx,hk',hb⟩ := hc.1
  obtain ⟨ys,hy,hy'⟩ := hv (n+w+G) (by omega)
  have hf := few hk hc hn hx hk' hb (G:=G) hy
  have hh : k≤(high c H ys).length := many hy hf (Nat.le_of_eq hy'.symm)
  have he : Row s P T (A+w+G) (n+w+G) w (high c H ys) := hy.select _
  refine ⟨n,xs.take k,(high c H ys).take k,by unfold Z at hn;omega,
    hx.take k,he.take k,?_,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left hk']
  · rw [List.length_take,Nat.min_eq_left hh]
  intro x hr y hs
  have h₁ := hb x (List.mem_of_mem_take hr)
  have h₂ : c+H<y.1 := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hs)).2
  omega

theorem Mesh.common (h : Mesh s P T A H G n M k xs ys) :
    Row s P T A n (2*M+G) (xs++ys) := by
  refine ⟨List.pairwise_append.mpr ⟨h.left.order,h.right.order,?_⟩,?_⟩
  · intro x hx y hy
    have := (h.left.each x hx).before
    have := (h.right.each y hy).after
    omega
  intro x hx
  rcases List.mem_append.mp hx with hh|hh
  · have hu := h.left.each x hh
    have := hu.old
    exact hu.wider (by omega) (Nat.le_refl _) (by omega)
  have hu := h.right.each x hh
  have := hu.old
  exact hu.wider (by omega) (by omega) (by omega)

theorem Mesh.cross (h : Mesh s P T A H G n M k xs ys) (hx : x∈xs) (hy : y∈ys) :
    x.1+H<y.1 ∧ y.1+A<n ∧ n<x.2 ∧ x.2+G+1<y.2 := by
  have h₁ := (h.left.each x hx).before
  have h₂ := (h.left.each x hx).after
  have h₃ := (h.right.each y hy).old
  have h₄ := (h.right.each y hy).after
  exact ⟨h.separated x hx y hy,by omega,h₂,by omega⟩

theorem Mesh.distinct (h : Mesh s P T A H G n M k xs ys) :
    ((xs++ys).map Prod.fst).Nodup ∧
      ((xs++ys).map (fun x => (run s x.1).pos)).Nodup :=
  ⟨h.common.starts,h.common.sites⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
