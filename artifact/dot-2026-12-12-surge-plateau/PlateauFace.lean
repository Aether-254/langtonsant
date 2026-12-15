import RateGain

/-!
# A common horizontal extension principle

If a witness disappears and the next profile stays below t
for d steps, enough height excess places old-profile witnesses
all the way to distance d, losing at most one level. This
will be used both at individual scales and at deep drops.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Patch (Guard Adj)
open Rate (base base_pos exact_base cost cost_ge cost_down cost_next
  skyline sky_le erased straight sky_flip)
noncomputable section

def Along (u v : Int → Nat) (k : Nat) :=
  ∀ (x : Int) (t d : Nat), v x < t → t ≤ u x →
    64*d*Rate.base k^t ≤ Rate.base k^(u x) →
    (∀ i : Nat, i<d → v (x+i)<t) →
    u x ≤ u (x+d)+1

structure Face (u v : Int → Nat) (k M : Nat) : Prop where
  bound : ∀ x, u x≤M
  down : ∀ x, v x≤u x
  slope : ∀ x z, v x ≤ v z + (x-z).natAbs
  right : Along u v k
  left : Along (fun z => u (-z)) (fun z => v (-z)) k

variable {s : State} {n K k M : Nat} {A : List Point}

theorem along (g : Guard s n A K) (hk : 0<K) (k M : Nat) (y : Int) :
    Along (skyline s n A K k M y) (skyline s n A K k M (y+1)) k := by
  intro x t d hx ht hc hw
  by_cases hd : d=0
  · subst d;simp
  let r := skyline s n A K k M y x
  have hM : r≤M := sky_le _ _ _ _ _ _ _ _
  have hu : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le hx ht)
  obtain ⟨hp,hv⟩ := erased (Nat.lt_of_lt_of_le hx ht)
  have hg := cost_ge A K k y t
  have hq : 64*d*cost A K k y t ≤ cost A K k y r := by
    simp only [cost,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have wall (i : Nat) (hi : i<d) (hm : (x+i,y)∈A) :
      visits s n (x+i,y+1) ≤ cost A K k y t := by
    apply Nat.le_of_not_gt
    intro hh
    have ha := g.next hm (q:=(x+i,y+1)) (by simp only [Adj];omega)
      (Nat.lt_of_le_of_lt hg hh)
    exact Nat.not_lt_of_ge (Rate.start (Nat.le_trans ht hM) (Int.le_refl _) ha
      (Nat.lt_of_le_of_lt (cost_down _ _ _ _ (by omega)) hh)) (hw i hi)
  obtain ⟨ha,hb⟩ := straight g hp hg (by omega) (by omega)
    (Nat.lt_of_le_of_lt hq hv) d (Nat.le_refl _) wall
  have hv' : 4*cost A K k y (r-1) ≤ cost A K k y r := by
    conv => rhs; rw [show r=r-1+1 by omega,cost_next]
    apply Nat.mul_le_mul_right
    have := Nat.pow_pos (n:=k) (by decide : 0<2)
    omega
  change cost A K k y r < _ at hv
  have hs := Rate.start (s:=s) (n:=n) (K:=K) (k:=k) (M:=M) (i:=r-1)
    (by omega) (Int.le_refl _) ha (by omega)
  change r ≤ _
  omega

theorem face (g : Guard s n A K) (hk : 0<K) (k M : Nat) (y : Int) :
    Face (skyline s n A K k M y) (skyline s n A K k M (y+1)) k M := by
  refine ⟨sky_le _ _ _ _ _ _ _,Rate.down _ _ _ _ _ _ _,Rate.slope g hk _ _ _,
    along g hk _ _ _,?_⟩
  have hu (z : Int) : (fun x => skyline s n A K k M z (-x)) =
      skyline (mirror s) n (A.map reflect) K k M z := by
    funext x
    rw [←sky_flip,Int.neg_neg]
  rw [hu,hu]
  exact along g.reflect hk _ _ _

end
end LangtonsAnt.RangePower.Surge.Plateau
