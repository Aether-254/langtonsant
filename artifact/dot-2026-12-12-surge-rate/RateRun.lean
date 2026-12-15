import RateSlope

/-!
# A missing transverse witness forces a long erased interval

A level with extra height e at scale j pays for a straight arm of
length at least span j times 2^e. Each site of that arm must have
changed at the current cut.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Patch (Guard Adj)
noncomputable section

def RunRight (u v : Int → Nat) (k : Nat) : Prop :=
  ∀ j≤k, ∀ (t e : Nat) (x r : Int), x<r → u r<t →
    (∀ z, x≤z → z<r → v z<t) → u x=t+slack k+1+e →
    ∀ i : Nat, i<span j*2^e → x+i<r ∧ t+slack k≤u (x+i)

variable {s : State} {A : List Point} {K k M n i j t e : Nat} {x y z : Int}

theorem reserve (A : List Point) (K k t e : Nat) (y : Int) :
    64*base k^(slack k+e)*cost A K k y t ≤ cost A K k y (t+slack k+1+e) := by
  rw [show t+slack k+1+e=t+(slack k+e)+1 by omega,cost_next,cost_add,Nat.mul_assoc 64]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem run_right (g : Guard s n A K) (hk : 0<K) (k M : Nat) (y : Int) :
    RunRight (skyline s n A K k M y) (skyline s n A K k M (y+1)) k := by
  intro j hj t e x r hr hc hn he
  have ht := sky_le s n A K k M y x
  have hh := hn x (Int.le_refl _) hr
  obtain ⟨hp,hv⟩ := erased (show skyline s n A K k M (y+1) x < skyline s n A K k M y x
    by omega)
  rw [he] at hv
  have hs := Nat.lt_of_le_of_lt (reserve _ _ _ _ _ _) hv
  have hg := cost_ge A K k y t
  have reach (i : Nat) (hi : i≤base k^(slack k+e)) (hu : x+i≤r) :
      t+slack k ≤ skyline s n A K k M y (x+i) := by
    have wall (a : Nat) (ha : a<i) (hm : (x+a,y)∈A) :
        visits s n (x+a,y+1) ≤ cost A K k y t := by
      apply Nat.le_of_not_gt
      intro hv'
      have hq := g.next hm (q:=(x+a,y+1)) (by simp only [Adj];omega)
        (Nat.lt_of_le_of_lt hg hv')
      exact Nat.not_lt_of_ge (start (by omega) (Int.le_refl _) hq
        (Nat.lt_of_le_of_lt (cost_down _ _ _ _ (by omega)) hv')) (hn (x+a) (by omega) (by omega))
    obtain ⟨ha,hp'⟩ := straight g hp hg (by omega) (Nat.pow_pos (base_pos k)) hs i hi wall
    have hw := cost_level A K k y (show t+slack k ≤ t+(slack k+e) by omega)
    rw [cost_add (i:=t) (j:=slack k+e)] at hw
    rw [Nat.mul_assoc 64] at hs
    exact start (by omega) (Int.le_refl _) ha (by omega)
  intro i hi
  have hd := Nat.le_trans (Nat.le_of_lt hi) (stretch hj e)
  have hl : x+i<r := by
    apply Int.lt_of_not_ge
    intro hb
    have hm := reach (r-x).toNat (Nat.le_trans (by omega) hd) (by omega)
    rw [show x+↑(r-x).toNat=r by omega] at hm
    omega
  exact ⟨hl,reach i hd (Int.le_of_lt hl)⟩

theorem run_flip (g : Guard s n A K) (hk : 0<K) (k M : Nat) (y : Int) :
    RunRight (fun x => skyline s n A K k M y (-x))
      (fun x => skyline s n A K k M (y+1) (-x)) k := by
  have hu (z : Int) : (fun x => skyline s n A K k M z (-x)) =
      skyline (mirror s) n (A.map reflect) K k M z := by
    funext x
    rw [←sky_flip,Int.neg_neg]
  rw [hu,hu]
  exact run_right g.reflect hk k M y

end
end LangtonsAnt.RangePower.Surge.Rate
