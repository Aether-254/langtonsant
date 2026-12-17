import SignLaceCross

/-!
# A common untouched black block and a localized terminal cluster

The 2k distinct sites stay black throughout the same A+1 consecutive
snapshots. The witness n can be chosen cofinally. No assertion that
these crossings occur in every late window is made.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral Bilateral.Active Age

variable {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}

open LangtonsAnt.Onset.Cost

theorem Mesh.protected (h : Mesh s P T A H G n M k xs ys)
    (hx : x∈xs++ys) (hi : n-A≤i) (ht : i≤n) :
    (run s i).board (run s x.1).pos=true ∧ (run s i).pos≠(run s x.1).pos ∧
      Hunt.Black (run s i) (x.2-i) := by
  have hh := h.common.each x hx
  have hu := hh.old
  have hv := hh.after
  exact ⟨hh.ink (by omega) ht,hh.visit.clear i (by omega) (by omega),
    Age.fresh hh.visit (by omega) (by omega) hh.black⟩

theorem Mesh.cluster (h : Mesh s P T A H G n M k xs ys) (hx : x∈xs++ys) :
    Near (run s n).pos (run s x.1).pos (M+G/2) := by
  have hh := h.common.each x hx
  have h₁ := hh.after
  have h₂ := hh.before
  rw [hh.visit.same]
  exact Bridge.speed s (by omega) (by omega)

theorem Mesh.block (h : Mesh s P T A H G n M k xs ys) (hk : 0<k) :
    T+A<n ∧
    ∃ ps : List Point, ps.length=2*k ∧ ps.Nodup ∧
      ∀ p∈ps, Near (run s n).pos p (M+G/2) ∧
        (∀ i, n-A≤i → i≤n → (run s i).board p=true ∧ (run s i).pos≠p) ∧
        ∃ j, n<j ∧ j<n+(2*M+G) ∧ (run s j).pos=p ∧ readColor s j=true := by
  have hl := h.count₁
  have hr := h.count₂
  refine ⟨?_,(xs++ys).map (fun x => (run s x.1).pos),?_,h.distinct.2,?_⟩
  · cases xs with
    | nil => simp at hl;omega
    | cons x xs =>
      have hh := h.left.each x List.mem_cons_self
      have := hh.start
      have := hh.old
      omega
  · rw [List.length_map,List.length_append,hl,hr];omega
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have hh := h.common.each x hx
  refine ⟨h.cluster hx,?_,x.2,hh.after,hh.before,hh.visit.same.symm,hh.black⟩
  intro i hi ht
  obtain ⟨hu,hv,_⟩ := h.protected hx hi ht
  exact ⟨hu,hv⟩

def Grids (s : State) (P D : Nat) :=
  ∀ T A H G B k, 0<k → ∃ n xs ys, B≤n ∧
    Mesh s P T A H G n ((2*k-1+H)*D) k xs ys

theorem cofinal_grids (h : FrequentOld s P D) : Grids s P D :=
  fun T A H G B _ => build h T A H G B

theorem interlace (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ Grids s P D := by
  obtain ⟨D,hd,hf⟩ := Age.fixed hs h hp hu
  exact ⟨D,hd,cofinal_grids hf⟩

theorem conditional (hs : Supply s) (h : Stable s 104)
    (hb : (∃ z, Cluster s z ∧ Supply z) → EventuallyStandard s)
    (hn : ¬EventuallyStandard s) : ∃ D, 0<D ∧ Grids s 104 D :=
  interlace hs h (by omega) (fun z hz hz' => hn (hb ⟨z,hz,hz'⟩))

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
