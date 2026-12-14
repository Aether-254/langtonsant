import ProfileEnergy

/-!
# A large query count sends a beam along a row

For each direction use the first cell with count at most K as the far
boundary in the integrated row-current inequality. Every intervening
cell is then known to exceed K, not just the transverse witness.
-/

namespace LangtonsAnt.RangePower.Profile
open AxialCurrent (row_bound port_axes)
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def Stored (s : State) (n : Nat) (A : List Point) :=
  ∀ p, 0 < visits s n p → p∈A

def radix (T : Nat) := 32*(T+1)

theorem radix_pos (T : Nat) : 0<radix T := by unfold radix;omega

theorem stored (s : State) (n : Nat) : Stored s n (sites s n) := fun _ => mem_sites

variable {s : State} {n K : Nat} {A : List Point} {x y : Int}

theorem Stored.reflect (h : Stored s n A) :
    Stored (mirror s) n (A.map RangePower.reflect) := by
  intro p hp
  have hi : 0 < visits s n (RangePower.reflect p) := by
    rw [←mirror_visits,show RangePower.reflect (RangePower.reflect p)=p by
      simp [RangePower.reflect]]
    exact hp
  exact List.mem_map.mpr ⟨_,h _ hi,by simp [RangePower.reflect]⟩

theorem Stored.transpose (h : Stored s n A) :
    Stored (swap s) n (A.map (fun p => (p.2,p.1))) := by
  rintro ⟨u,v⟩ hv
  rw [swap_visits] at hv
  exact List.mem_map.mpr ⟨_,h _ hv,rfl⟩

private theorem empty_right (h : Stored s n A) (x y : Int) :
    ∃ j : Nat, j≤A.length ∧ visits s n (x+j,y) = 0 := by
  apply Classical.byContradiction
  intro hc
  have hs : List.range (A.length+1) ⊆ A.map (fun p => (p.1-x).toNat) := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hv : 0 < visits s n (x+j,y) := Nat.pos_of_ne_zero (fun he => hc ⟨j,by omega,he⟩)
    exact List.mem_map.mpr ⟨_,h _ hv,by dsimp only;omega⟩
  have hh := List.nodup_range.length_le_of_subset hs
  rw [List.length_range,List.length_map] at hh
  omega

theorem current_bound {d T : Nat} (hd : d≤T) (hK : 0<K)
    (he : visits s n (x+d,y) ≤ K)
    (hn : ∀ q : Int, x≤q → q<x+d → visits s n (q,y+1) ≤ K) :
    visits s n (x,y) ≤ radix T * K := by
  have hr := row_bound (s:=s) (n:=n) (d:=d) (K:=K) (B:=K+4) (p:=(x,y))
    he (fun q h₁ h₂ => Nat.add_le_add_right (hn q h₁ h₂) 4)
  have hv := (port_axes s (x,y) n).1
  have hb := Nat.mul_le_mul hd (show 2*(K+4) ≤ 10*K by omega)
  rw [Nat.mul_left_comm T 10] at hb
  unfold visits radix
  rw [Nat.mul_assoc,Nat.succ_mul T K]
  omega

theorem Stored.right (h : Stored s n A) (hK : 0<K)
    (hv : radix A.length * K < visits s n (x,y)) :
    ∃ q : Int, x≤q ∧ K < visits s n (q,y+1) ∧
      ∀ z : Int, x≤z → z≤q → K < visits s n (z,y) := by
  obtain ⟨d,hd,h₀⟩ := empty_right h x y
  have he : visits s n (x+d,y) ≤ K := by omega
  clear h₀
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hb : ∃ j : Nat, j < d ∧ visits s n (x+j,y) ≤ K
    · obtain ⟨j,hj,hc⟩ := hb
      exact ih j hj (by omega) hc
    have ht : ∃ q : Int, x≤q ∧ q<x+d ∧ K < visits s n (q,y+1) := by
      apply Classical.byContradiction
      intro hc
      exact Nat.not_lt_of_ge
        (current_bound hd hK he (fun q h₁ h₂ => Nat.le_of_not_gt
          (fun hu => hc ⟨q,h₁,h₂,hu⟩))) hv
    obtain ⟨q,h₁,h₂,hq⟩ := ht
    refine ⟨q,h₁,hq,?_⟩
    intro z hz hz'
    apply Nat.lt_of_not_ge
    intro hsmall
    exact hb ⟨(z-x).toNat,by omega,by rwa [show x+↑(z-x).toNat=z by omega]⟩

theorem Stored.left (h : Stored s n A) (hK : 0<K)
    (hv : radix A.length * K < visits s n (x,y)) :
    ∃ p : Int, p≤x ∧ K < visits s n (p,y+1) ∧
      ∀ z : Int, p≤z → z≤x → K < visits s n (z,y) := by
  have ht : radix (A.map RangePower.reflect).length * K < visits (mirror s) n (-x,y) := by
    rw [List.length_map]
    exact (mirror_visits s n (x,y)).symm ▸ hv
  obtain ⟨q,hq,hu,hh⟩ := h.reflect.right hK ht
  refine ⟨-q,by omega,?_,?_⟩
  · rw [←mirror_visits,show RangePower.reflect (-q,y+1)=(q,y+1) by simp [RangePower.reflect]]
    exact hu
  · intro z hz hz'
    rw [←mirror_visits]
    exact hh (-z) (by omega) (by omega)

theorem Stored.east (h : Stored s n A) (hK : 0<K)
    (hv : radix A.length * K < visits s n (x,y)) :
    ∃ z : Int, y≤z ∧ K < visits s n (x+1,z) := by
  have ht : radix (A.map (fun p => (p.2,p.1))).length * K < visits (swap s) n (y,x) := by
    rw [List.length_map,swap_visits];exact hv
  obtain ⟨q,hq,hu,_⟩ := h.transpose.right hK ht
  rw [swap_visits] at hu
  exact ⟨q,hq,hu⟩

theorem Stored.west (h : Stored s n A) (hK : 0<K)
    (hv : radix A.length * K < visits s n (x,y)) :
    ∃ z : Int, y≤z ∧ K < visits s n (x-1,z) := by
  have ht : radix (A.map RangePower.reflect).length * K < visits (mirror s) n (-x,y) := by
    rw [List.length_map]
    exact (mirror_visits s n (x,y)).symm ▸ hv
  obtain ⟨q,hq,hu⟩ := h.reflect.east hK ht
  refine ⟨q,hq,?_⟩
  rw [←mirror_visits,show RangePower.reflect (x-1,q)=(-x+1,q) by
    simp [RangePower.reflect];omega]
  exact hu

end
end LangtonsAnt.RangePower.Profile
