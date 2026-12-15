import SurgeTower
import ConeQuarter

/-!
# Pairing disjoint half-planes

The first upward witness costs a level but allows the entire root
row to be omitted from the bill. Use a reflected copy for the lower
half-plane. The same accounting works with other profile thresholds.
-/

namespace LangtonsAnt.RangePower.Surge
open Patch (Guard limit height)
open Profile (Fall levels drops radix)
noncomputable section

variable {A : List Point} {s : State} {n K H k X Y : Nat} {p : Point}

def side (A : List Point) (p : Point) := (future A (p.2+1)).length

private theorem counted (A : List Point) (p : Point) :
    side A p = Root.Cone.count A (fun q => p.2<q.2) := by
  unfold side future Root.Cone.count
  congr 2
  funext q
  by_cases h : p.2<q.2
  · simp [h,show p.2+1≤q.2 by omega]
  · simp [h,show ¬p.2+1≤q.2 by omega]

theorem separate (hp : p∈A) :
    side A p + side (A.map Root.Cone.flipY) (Root.Cone.flipY p) ≤ A.length-1 := by
  have h₁ := Root.Cone.disjoint (P:=fun z => p.2<z.2) (Q:=fun z => z.2<p.2)
    (R:=fun z => z≠p) A
    (by intro z hz he;subst z;omega) (by intro z hz he;subst z;omega)
    (by intro z hz;omega)
  have h₂ := Root.Cone.cost (P:=fun z => z≠p) (R:=fun _ => True) hp trivial
    (by simp) (fun _ _ => trivial)
  have ht : Root.Cone.count A (fun _ => True) = A.length := by simp [Root.Cone.count]
  rw [counted,counted,Root.Cone.count_map]
  simp only [Root.Cone.flipY,Int.neg_lt_neg_iff]
  omega

theorem paired (g : Guard s n A K) (hp : p∈A) (f : Nat → Nat)
    (hv : f A.length < visits s n p)
    (high : ∀ t B q, Guard t n B K → q∈B → f B.length < visits t n q →
      X ≤ Y * side B q) : X*2 ≤ Y*(A.length-1) := by
  obtain ⟨t,ht,he⟩ := Root.Cone.flipped g p
  have h₁ := high s A p g hp hv
  have h₂ := high t _ (Root.Cone.flipY p) ht (List.mem_map.mpr ⟨_,hp,rfl⟩)
    (by rwa [List.length_map,he])
  have hh := Nat.mul_le_mul_left Y (separate hp)
  rw [Nat.mul_add] at hh
  omega

def exactPermit {u v : Int → Nat} (h : Fall u v) (k H : Nat) : Permit u v k 0 0 1 H where
  tax := fun _ _ _ => 0
  down := h.down
  slope := h.slope
  price := by intro j hj x;simp [Profile.levels_const]
  splitPay := by
    intro j _ l m a x hl hr hx he _ hd
    obtain ⟨r,t,h₁,h₂,h₃,h₄,hi⟩ := h.beam x (a+radius j) hd
    have hl' : l≤r := Int.le_of_not_gt (fun hn => by have := hi (l-1) (by omega) (by omega);omega)
    have hr' : t<l+m := Int.lt_of_not_ge (fun hn => by have := hi (l+m) (by omega) (by omega);omega)
    exact Or.inl ⟨r,t,hl',h₁,h₂,hr',h₃,h₄⟩

theorem exactTower (g : Guard s n A K) (hk : 0<K) (U k H : Nat) :
    Tower (height s n A K U) A k 0 0 1 H where
  positive := by decide
  permit := fun y => ⟨exactPermit (g.fall hk U y) k H⟩
  source := by
    intro y x hu
    obtain ⟨z,hz,he,_⟩ := Patch.source hu (Nat.le_refl _)
    exact ⟨z,hz,he⟩
  charge := fun _ _ => Patch.change_mem

theorem upper (g : Guard s n A K) (hk : 0<K) (hp : p∈A)
    (hv : limit A K (H+span k+1) < visits s n p) :
    H*2^k ≤ (k+2)*side A p := by
  obtain ⟨x,y⟩ := p
  let U := H+span k+1
  have h₀ : H+span k+1 ≤ height s n A K U y x :=
    Patch.start (Nat.le_refl _) (Int.le_refl _) hp hv
  obtain ⟨r,_,_,_,hh,_⟩ := (g.fall hk U y).beam x _ h₀
  exact (exactTower g hk U k H).depth hh

theorem many (g : Guard s n A K) (hk : 0<K) (hp : p∈A)
    (hv : limit A K (H+span k+1) < visits s n p) :
    H * 2^(k+1) ≤ (k+2)*(A.length-1) := by
  rw [Nat.pow_succ,←Nat.mul_assoc]
  exact paired g hp (fun m => radix m^(H+span k+1)*K) hv
    (fun _ _ _ gt hq ht => upper gt hk hq ht)

def exponent (m k : Nat) := (k+2)*(m-1)/2^(k+1)+1+span k+1

theorem pressure (g : Guard s n A K) (hk : 0<K) (hp : p∈A) (k : Nat) :
    visits s n p ≤ radix A.length ^ exponent A.length k * K := by
  apply Nat.le_of_not_gt
  intro hv
  have hh := many (k:=k) (H:=(k+2)*(A.length-1)/2^(k+1)+1) g hk hp hv
  exact Nat.not_lt_of_ge hh (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))

end
end LangtonsAnt.RangePower.Surge
