import ProfileGain

/-!
# Row beams inside an arbitrary finite patch

Only exterior sites adjacent to the patch are constrained. In particular
there is no restriction on the rest of the trajectory.
-/

namespace LangtonsAnt.RangePower.Patch
open Profile (radix current_bound)
noncomputable section

def Adj (p q : Point) : Prop := (p.1-q.1).natAbs + (p.2-q.2).natAbs = 1

def Rim (A : List Point) (q : Point) : Prop :=
  q ∉ A ∧ ∃ p ∈ A, Adj p q

def Guard (s : State) (n : Nat) (A : List Point) (K : Nat) : Prop :=
  ∀ q, Rim A q → visits s n q ≤ K

variable {s : State} {n K L : Nat} {A : List Point} {x y : Int} {p q : Point}

theorem Guard.next (g : Guard s n A K) (hp : p ∈ A) (ha : Adj p q)
    (hq : K < visits s n q) : q ∈ A :=
  Classical.byContradiction (fun hn => Nat.not_lt_of_ge (g q ⟨hn,p,hp,ha⟩) hq)

theorem Guard.reflect (g : Guard s n A K) :
    Guard (mirror s) n (A.map RangePower.reflect) K := by
  rintro q ⟨hq,r,hr,ha⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have he : RangePower.reflect (RangePower.reflect q)=q := by simp [RangePower.reflect]
  have hm : RangePower.reflect q ∉ A :=
    fun h => hq (List.mem_map.mpr ⟨_,h,he⟩)
  have hb : Adj p (RangePower.reflect q) := by
    simp only [Adj,RangePower.reflect] at ha ⊢;omega
  have hv := g _ ⟨hm,p,hp,hb⟩
  rwa [←mirror_visits,he] at hv

theorem Guard.transpose (g : Guard s n A K) :
    Guard (swap s) n (A.map (fun p => (p.2,p.1))) K := by
  rintro ⟨x,y⟩ ⟨hq,r,hr,ha⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hm : (y,x) ∉ A := fun h => hq (List.mem_map.mpr ⟨_,h,rfl⟩)
  have hb : Adj p (y,x) := by simp only [Adj] at ha ⊢;omega
  rw [swap_visits]
  exact g _ ⟨hm,p,hp,hb⟩

private theorem cover (g : Guard s n A K) (hp : (x,y) ∈ A)
    (j : Nat) (h : ∀ i : Nat, i≤j → K < visits s n (x+i,y)) : (x+j,y) ∈ A := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    apply g.next (ih (fun i hi => h i (by omega))) _ (h _ (Nat.le_refl _))
    simp only [Adj];omega

private theorem barrier (g : Guard s n A K) (hp : (x,y) ∈ A) (hk : K≤L) :
    ∃ d : Nat, d≤A.length ∧ visits s n (x+d,y) ≤ L ∧
      ∀ i : Nat, i<d → L < visits s n (x+i,y) := by
  have he : ∃ j : Nat, j≤A.length ∧ visits s n (x+j,y) ≤ L := by
    apply Classical.byContradiction
    intro ha
    have hs : List.range (A.length+1) ⊆ A.map (fun p => (p.1-x).toNat) := by
      intro j hj
      have hj' := List.mem_range.mp hj
      have hm := cover g hp j (by
        intro i hi
        exact Nat.lt_of_le_of_lt hk (Nat.lt_of_not_ge (fun hv => ha ⟨i,by omega,hv⟩)))
      exact List.mem_map.mpr ⟨_,hm,by dsimp only;omega⟩
    have hh := List.nodup_range.length_le_of_subset hs
    rw [List.length_range,List.length_map] at hh
    omega
  obtain ⟨d,hd,hv⟩ := he
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hc : ∃ i : Nat, i < d ∧ visits s n (x+i,y) ≤ L
    · obtain ⟨i,hi,he⟩ := hc
      exact ih i hi (by omega) he
    · exact ⟨d,hd,hv,fun i hi => Nat.lt_of_not_ge (fun he => hc ⟨i,hi,he⟩)⟩

theorem Guard.right (g : Guard s n A K) (hp : (x,y) ∈ A) (hk : K≤L) (hL : 0<L)
    (hv : radix A.length * L < visits s n (x,y)) :
    ∃ q : Int, x≤q ∧ (q,y+1) ∈ A ∧ L < visits s n (q,y+1) ∧
      ∀ z : Int, x≤z → z≤q → (z,y) ∈ A ∧ L < visits s n (z,y) := by
  obtain ⟨d,hd,he,hh⟩ := barrier g hp hk
  have ht : ∃ q : Int, x≤q ∧ q<x+d ∧ L < visits s n (q,y+1) := by
    apply Classical.byContradiction
    intro hc
    exact Nat.not_lt_of_ge
      (current_bound hd hL he (fun q h₁ h₂ => Nat.le_of_not_gt
        (fun hu => hc ⟨q,h₁,h₂,hu⟩))) hv
  obtain ⟨q,h₁,h₂,hq⟩ := ht
  have hs (z : Int) (hz : x≤z) (hz' : z≤q) : (z,y) ∈ A ∧ L < visits s n (z,y) := by
    let i := (z-x).toNat
    have hi : i<d ∧ x+i=z := by unfold i;omega
    have hm := cover g hp i (fun t ht => Nat.lt_of_le_of_lt hk (hh t (by omega)))
    have hv' := hh i hi.1
    rw [hi.2] at hm hv'
    exact ⟨hm,hv'⟩
  exact ⟨q,h₁,g.next (hs q h₁ (Int.le_refl _)).1 (by simp [Adj];omega)
    (Nat.lt_of_le_of_lt hk hq),hq,hs⟩

theorem Guard.left (g : Guard s n A K) (hp : (x,y) ∈ A) (hk : K≤L) (hL : 0<L)
    (hv : radix A.length * L < visits s n (x,y)) :
    ∃ p : Int, p≤x ∧ (p,y+1) ∈ A ∧ L < visits s n (p,y+1) ∧
      ∀ z : Int, p≤z → z≤x → (z,y) ∈ A ∧ L < visits s n (z,y) := by
  have ht : radix (A.map RangePower.reflect).length * L < visits (mirror s) n (-x,y) := by
    rw [List.length_map];exact (mirror_visits s n (x,y)).symm ▸ hv
  obtain ⟨q,hq,hm,hu,hh⟩ := g.reflect.right (List.mem_map.mpr ⟨_,hp,rfl⟩) hk hL ht
  have reflect_mem (w : Point) (ha : w ∈ A.map RangePower.reflect) :
      RangePower.reflect w ∈ A := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    simpa [RangePower.reflect] using hz
  refine ⟨-q,by omega,reflect_mem _ hm,?_,?_⟩
  · rw [←mirror_visits,show RangePower.reflect (-q,y+1)=(q,y+1) by simp [RangePower.reflect]]
    exact hu
  · intro z hz hz'
    obtain ⟨hm',hh'⟩ := hh (-z) (by omega) (by omega)
    refine ⟨by simpa [RangePower.reflect] using reflect_mem _ hm',?_⟩
    rw [←mirror_visits];exact hh'

theorem Guard.beside (g : Guard s n A K) (hp : (x,y) ∈ A)
    (hk : K≤L) (hL : 0<L) (hv : radix A.length * L < visits s n (x,y)) :
    (∃ z : Int, y≤z ∧ (x+1,z) ∈ A ∧ L < visits s n (x+1,z)) ∧
    (∃ z : Int, z≤y ∧ (x+1,z) ∈ A ∧ L < visits s n (x+1,z)) := by
  have ht : radix (A.map (fun p => (p.2,p.1))).length * L < visits (swap s) n (y,x) := by
    rw [List.length_map,swap_visits];exact hv
  have hm : (y,x) ∈ A.map (fun p => (p.2,p.1)) := List.mem_map.mpr ⟨_,hp,rfl⟩
  obtain ⟨q,hq,h₁,hu,_⟩ := g.transpose.right hm hk hL ht
  obtain ⟨r,hr,h₂,hw,_⟩ := g.transpose.left hm hk hL ht
  rw [swap_visits] at hu hw
  obtain ⟨⟨_,_⟩,hp₁,he₁⟩ := List.mem_map.mp h₁
  obtain ⟨⟨_,_⟩,hp₂,he₂⟩ := List.mem_map.mp h₂
  simp only [Prod.mk.injEq] at he₁ he₂
  exact ⟨⟨q,hq,by rw [he₁.1,he₁.2] at hp₁;exact hp₁,hu⟩,
    ⟨r,hr,by rw [he₂.1,he₂.2] at hp₂;exact hp₂,hw⟩⟩

theorem Guard.west (g : Guard s n A K) (hp : (x,y) ∈ A)
    (hk : K≤L) (hL : 0<L) (hv : radix A.length * L < visits s n (x,y)) :
    ∃ z : Int, y≤z ∧ (x-1,z) ∈ A ∧ L < visits s n (x-1,z) := by
  have ht : radix (A.map RangePower.reflect).length * L < visits (mirror s) n (-x,y) := by
    rw [List.length_map];exact (mirror_visits s n (x,y)).symm ▸ hv
  obtain ⟨q,hq,hm,hu⟩ := (g.reflect.beside (List.mem_map.mpr ⟨_,hp,rfl⟩) hk hL ht).1
  obtain ⟨⟨u,v⟩,hp',he⟩ := List.mem_map.mp hm
  simp only [RangePower.reflect,Prod.mk.injEq] at he
  refine ⟨q,hq,by rw [show u=x-1 by omega,he.2] at hp';exact hp',?_⟩
  rw [←mirror_visits,show RangePower.reflect (x-1,q)=(-x+1,q) by
    simp [RangePower.reflect];omega]
  exact hu

end
end LangtonsAnt.RangePower.Patch
