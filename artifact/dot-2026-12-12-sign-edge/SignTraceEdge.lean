import SignEdgeShift

/-!
# Arbitrary complete interlacings of distinct directed edges

Assuming stability, finite active stock and no finite-stock read limit,
a single scale D suffices for every requested grid and all time margins.
The arc at index j is the move from j to j+1. Thus j<n+M allows the
terminal head snapshot at n+M.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit Limit.Age Limit.Interlace Limit.Interlace.Labels

variable {s : State} {P D T A H G n M k : Nat} {xs ys : List (Nat × Nat)}
  {x y : Nat × Nat}

theorem Net.distinct (h : Net s T A H G n M k xs ys) :
    ((xs++ys).map (fun x => arc s x.1)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply h.ordered.imp_of_mem
  intro x y hx hy he
  obtain ⟨_,_,ha,_,hg⟩ := h.each x hx
  obtain ⟨_,hb,_,_,hv⟩ := h.each y hy
  intro hh
  exact hv.clear x.2 (by omega) he (hg.same.symm.trans hh)

theorem Net.starts (h : Net s T A H G n M k xs ys) :
    ((xs++ys).map Prod.fst).Nodup := by
  have hu := h.distinct
  rw [List.Nodup,List.pairwise_map] at hu ⊢
  exact hu.imp (fun hh he => hh (congrArg (arc s) he))

theorem Net.cross (h : Net s T A H G n M k xs ys) (hx : x∈xs) (hy : y∈ys) :
    x.1+H<y.1 ∧ y.1+A<n ∧ n<x.2 ∧ x.2+G<y.2 := by
  obtain ⟨ha,hb⟩ := h.separated x hx y hy
  exact ⟨ha,(h.each y (List.mem_append.mpr (.inr hy))).2.1,
    (h.each x (List.mem_append.mpr (.inl hx))).2.2.1,hb⟩

def Nets (s : State) (D : Nat) :=
  ∀ T A H G B k, 0<k → ∃ n xs ys, B≤n ∧
    Net s T A H G n (2*((4*k-2+H)*D)+G+1) k xs ys

theorem make (h : Grids s P D) : Nets s D := by
  intro T A H G B k hk
  let L := [true,false]
  have hf : ∀ x, mode s x∈L := by
    intro x
    cases he : mode s x <;> simp [L]
  obtain ⟨n,xs,ys,hn,hg⟩ := h (T+1) (A+1) (H+1) G (B+1) ((k-1)*L.length+1) (by omega)
  obtain ⟨p,_,as,bs,hh⟩ := Labels.thin (k:=k-1) (L:=L) hg hf
  have hu := transport hh
  have hl : 2*((k-1)*L.length+1)-1+(H+1) = 4*k-2+H := by
    have : L.length=2 := rfl
    rw [this]
    omega
  rw [hl, Nat.sub_add_cancel hk] at hu
  exact ⟨n-1,_,_,by omega,hu⟩

theorem supplied (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ Nets s D := by
  obtain ⟨D,hd,hg⟩ := interlace hs h hp hu
  exact ⟨D,hd,make hg⟩

theorem nonstandard (hs : Supply s) (h : Stable s 104)
    (hb : (∃ z, Cluster s z ∧ Supply z) → EventuallyStandard s)
    (hn : ¬EventuallyStandard s) :
    ∃ D, 0<D ∧ Nets s D :=
  supplied hs h (by omega) (fun z hz hf => hn (hb ⟨z,hz,hf⟩))

end LangtonsAnt.SignTrace.Grid.Local.Edge
