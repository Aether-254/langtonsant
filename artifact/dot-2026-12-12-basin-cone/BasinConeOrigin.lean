import BasinConeWest

/-!
# From a missing west neighbor to the exact two launch tables

Take the lowest visited signed height at X, on the entire run. The
missing-witness assumption implies a missing west neighbor there.
The first turn fixes parity; the whole cut and its west neighbor
must then satisfy the gate assumed by the local interpreter.
-/
namespace LangtonsAnt.Basin.Cone
open Grid

variable {s : State} {w N : Nat} {X Y y : Int} {q : Bool}

theorem Thin.low (ht : Thin s w) (hy : At s q X y) :
    ∃ b, At s q X b ∧ b≤y ∧ ∀ c, At s q X c → b≤c := by
  let P := fun n : Nat => ∃ b, At s q X b ∧ n=(b+w-y).toNat
  obtain ⟨n,⟨b,hb,hn⟩,hm⟩ := exists_first_nat P ⟨_,_,hy,rfl⟩
  have hb' := ht.signed hb hy
  have aux (c) (hc : At s q X c) : b≤c := by
    have hh := ht.signed hc hy
    have hh' : n≤(c+w-y).toNat :=
      Nat.le_of_not_gt fun hg => hm _ hg ⟨c,hc,rfl⟩
    omega
  exact ⟨b,hb,aux _ hy,aux⟩

theorem Thin.edge (ht : Thin s w) (hs : s.pos.1<X) (hc : Clear s X)
    (hy : At s q X y) (hm : ∀ c, At s q X c → y≤c)
    (hw : ∀ c, At s q (X-1) c → y+3≤c) :
    Edge s w q X (base w q y) := by
  have h : Mark s q X y := marked hy hs hc
    (.inl ⟨fun hu => by have := hm _ hu;omega,fun hu => by have := hw _ hu;omega⟩)
  refine ⟨hs,hc,?_,?_,?_⟩
  · cases q <;> simp [base,Mark,tag,sign] at h ⊢ <;> omega
  · intro v hv
    have hv' : At s q X (sign q v) := by rwa [At,sign_twice]
    have := hm _ hv'
    have := ht.signed hy hv'
    cases q <;> simp only [base,sign,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · intro v hv
    have hv' : At s q (X-1) (sign q v) := by rwa [At,sign_twice]
    have h1 := hw _ hv'
    cases q <;> simp [base,sign,gate] at h1 ⊢ <;> omega

theorem Closed.near (h : Closed w q) (ht : Thin s w) (hs : s.pos.1<X)
    (hc : Clear s X) (he : X+12≤(run s N).pos.1) (hy : At s q X y) :
    ∃ a, At s q (X-1) a ∧ a≤y+2 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨b,hb,hle,hm⟩ := ht.low hy
  apply h.reject ht he (ht.edge hs hc hb hm _)
  intro c hv
  exact Int.le_of_not_gt fun hg => hn ⟨c,hv,by omega⟩

theorem Closed.reach (h : Closed w q) (hf : FiniteSupport s.board)
    (he : East s) (ht : Thin s w) : ∃ A, Reach s A q := by
  obtain ⟨A,ha,hc⟩ := DiagonalStrip.fresh_east_cut hf
  refine ⟨A,?_⟩
  intro x y hx hy
  obtain ⟨N,hn⟩ := he (x+1+12)
  have hh := h.near ht (by omega : s.pos.1<x+1) (fun p hp => hc _ (by omega)) hn hy
  rwa [show x+1-1=x by omega] at hh

end LangtonsAnt.Basin.Cone
