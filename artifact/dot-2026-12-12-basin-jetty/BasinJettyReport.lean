import BasinJettyTime

/-!
# A chain of m exposed rank contacts costs 8m−3 actual queries

The three-rank box contains at least 7m−3 query times. Adding one
more rank and one more column gives the stronger bound. There is
no assertion of continuous occupancy or distinctness of the sites.
-/
namespace LangtonsAnt.Basin.Jetty
open Grid Gulf Pier Cone

variable {s : State} {q : Bool} {x r X y A a : Int} {m n : Nat} {P : Nat → Prop}

theorem Credit.span (h : Credit n P) (hn : 0<n) :
    ∃ i j, P i ∧ P j ∧ i+n≤j+1 := by
  obtain ⟨i,hi,hm⟩ := exists_first_nat P (h.occupied hn)
  apply Classical.byContradiction
  intro hh
  obtain ⟨v,hv,lv,pv⟩ := h
  have hs : v ⊆ List.range' i (n-1) := by
    intro j hj
    have h₀ : i≤j := Nat.le_of_not_gt (fun hlt => hm j hlt (pv j hj))
    have h₁ : ¬i+n≤j+1 := fun hu => hh ⟨i,j,hi,pv j hj,hu⟩
    exact List.mem_range'_1.mpr ⟨h₀,by omega⟩
  have he := hv.length_le_of_subset hs
  rw [List.length_range'] at he
  omega

structure Price (s : State) (q : Bool) (x r : Int) (m : Nat) : Prop where
  core : Credit (7*m-3) (Box s q x r m 2)
  full : Credit (8*m-3) (Box s q x r (m+1) 3)
  span : ∃ i j, Box s q x r (m+1) 3 i ∧ Box s q x r (m+1) 3 j ∧ i+8*m≤j+4

theorem Chain.price (a : Chain s q x r m) (h : 2≤m) : Price s q x r m := by
  refine ⟨a.rows h,a.box h,?_⟩
  obtain ⟨i,j,p,u,hv⟩ := (a.box h).span (by omega)
  exact ⟨i,j,p,u,by omega⟩

theorem western (w : Inlet.Wall s q X y) (hs : s.pos.1<x-1) (hc : Clear s (x-1))
    (he : x+m≤X) (h : 2≤m)
    (v : ∀ t, x≤t → t<x+m → At s q t (X+y+2-t)) :
    Price s q x (X+y+2) m := by
  apply Chain.price _ h
  exact ⟨hs,hc,fun t _ hu p => by have := w (by omega) p;omega,v⟩

theorem breach (b : Reed.Breach s q A a X y) (ht : Thin s 11)
    (hl : A≤x) (he : x+m≤X) (h : 2≤m)
    (v : ∀ t, x≤t → t<x+m → At s q t (X+y+2-t)) :
    A<x ∧ Price s q x (X+y+2) m := by
  have hx := b.extend ht hl (v x (by omega) (by omega)) (by omega)
  have := b.side
  refine ⟨hx,Chain.price ⟨by omega,fun p hp => b.blank p (by omega),?_,v⟩ h⟩
  intro t l u p
  have := b.charge ht (by omega) (by omega) p
  omega

end LangtonsAnt.Basin.Jetty
