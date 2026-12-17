import SignLabelThin

/-!
# Two cofinal selections

First fix labels for a single scale cofinally in time, then fix labels
cofinally in the scale. Thus the labels precede all choices; for each
request the terminal-window width can also precede both time cutoffs.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

def Recur (s : State) (P A H G M k : Nat) (f : Nat × Nat → α) (u v : α) :=
  ∀ T B, ∃ n xs ys, B≤n ∧ Painted s P T A H G n M k f u v xs ys

def stage (D q j : Nat) := (2*(j*q+1)-1+j)*D

def Lasting (s : State) (P D q : Nat) (f : Nat × Nat → α) (u v : α) :=
  ∀ r, ∃ j, r≤j ∧ Recur s P j j j (stage D q j) (j+1) f u v

theorem recur (h : Grids s P D) (hf : ∀ x, f x∈L) (j : Nat) :
    ∃ p∈cart L L, Recur s P j j j (stage D L.length j) (j+1) f p.1 p.2 := by
  let R := fun (p : α × α) i => p∈cart L L ∧
    ∃ n xs ys, i≤n ∧ Painted s P i j j j n (stage D L.length j) (j+1) f p.1 p.2 xs ys
  have hh (i : Nat) : ∃ p∈cart L L, R p i := by
    obtain ⟨n,xs,ys,hn,hg⟩ := h i j j j i (j*L.length+1) (by omega)
    obtain ⟨p,hp,as,bs,hl⟩ := thin hg hf
    exact ⟨p,hp,hp,n,as,bs,hn,hl⟩
  obtain ⟨p,hp⟩ := common hh
  obtain ⟨_,_,he,_⟩ := hp 0
  refine ⟨p,he,?_⟩
  intro T B
  obtain ⟨i,hi,_,n,xs,ys,hn,hg⟩ := hp (max T B)
  have hu := hg.shrink (by omega : T≤i) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at hu
  exact ⟨n,xs,ys,by omega,hu⟩

theorem lasting (h : Grids s P D) (hf : ∀ x, f x∈L) :
    ∃ u v, Lasting s P D L.length f u v := by
  obtain ⟨p,hp⟩ := common (recur h hf)
  exact ⟨p.1,p.2,hp⟩

theorem Lasting.scales {q : Nat} (h : Lasting s P D q f u v) (A H G k : Nat) :
    ∃ j, k≤j ∧ Recur s P A H G (stage D q j+j-G) (j+1) f u v := by
  obtain ⟨j,hj,hr⟩ := h (max k (max A (max H G)))
  refine ⟨j,by omega,?_⟩
  intro T B
  obtain ⟨n,xs,ys,hn,hp⟩ := hr T B
  exact ⟨n,xs,ys,hn,hp.shrink (Nat.le_refl _) (by omega) (by omega) (by omega)⟩

theorem Lasting.fixed {q : Nat} (h : Lasting s P D q f u v) (A H G k : Nat) :
    ∃ M, Recur s P A H G M k f u v := by
  obtain ⟨j,hj,hr⟩ := h.scales A H G k
  refine ⟨stage D q j+j-G,?_⟩
  intro T B
  obtain ⟨n,xs,ys,hn,hp⟩ := hr T B
  exact ⟨n,_,_,hn,hp.reduce (by omega : k≤j+1)⟩

theorem width_bound (D q j G : Nat) :
    stage D q j+j-G≤(2*((j+1)*q)+(j+1))*D+(j+1) := by
  have he : 2*(j*q+1)-1+j≤2*((j+1)*q)+(j+1) := by
    rw [Nat.succ_mul j q];omega
  have := Nat.mul_le_mul_right D he
  unfold stage
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
