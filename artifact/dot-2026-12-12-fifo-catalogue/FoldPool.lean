import FoldMenus

/-!
# A finite pool independent of period and drift

Every phase on a B-detectable circuit belongs to the same finite
pool. At least one phase also fits the smaller traffic quota list.
No period or drift bound is an input to either list.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {v : Point} {B P n i : Nat} {l r : List Int}

theorem climb_turns (hc : climb B l n=l) (k : Nat) : climb B l (n*k)=l := by
  induction k with
  | zero => rw [Nat.mul_zero,climb]
  | succ k ih => rw [Nat.mul_succ,climb_add,ih,hc]

theorem circuit_live (h : circuit B l n=some (v,P)) (j : Nat) :
    live B (climb B l j)=true := by
  obtain ⟨hn,hg,hc,_⟩ := circuit_iff.mp h
  rw [←Nat.div_add_mod j n,climb_add,climb_turns hc]
  exact hg _ (Nat.mod_lt _ hn)

theorem circuit_minimum (h : circuit B l n=some (v,P)) : 2≤B := by
  have ht := circuit_sound h
  have he := (circuit_fits h (i:=0) (circuit_iff.mp h).1).2
  rw [climb] at he
  have := test_delay_mod ht
  omega

theorem circuit_pool (h : circuit B l n=some (v,P)) : l∈pool B := by
  have hb := circuit_minimum h
  obtain ⟨hn,_,hc,_⟩ := circuit_iff.mp h
  let D := depth B
  have hd : D≤n*D := by simpa using Nat.mul_le_mul_right D hn
  have hv : ∀ j, j≤D → live B (climb B (climb B l (n*D-D)) j)=true := by
    intro j _
    rw [←climb_add]
    exact circuit_live h _
  have hp := live_segment_cost hv hb
  change EvenAt 0 (climb B (climb B l (n*D-D)) D) ∧
    expense 0 (climb B (climb B l (n*D-D)) D)≤allowance B at hp
  rw [←climb_add,Nat.sub_add_cancel hd,climb_turns hc] at hp
  exact pool_iff.mpr hp

theorem horizon_pool (ht : test v P l=true) (hb : horizon v P l≤B) :
    orbit v P l ⊆ pool B := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := orbit_mem.mp hr
  exact circuit_pool ((test_cutoff (test_climb ht j).1).mpr
    (by rwa [horizon_phase ht]))

theorem horizon_period (ht : test v P l=true) (hb : horizon v P l≤B) :
    P≤B*v.1.toNat := by
  have he := (circuit_iff.mp ((test_cutoff ht).mpr hb)).2.2.2.2
  exact he ▸ elapsed_le B l v.1.toNat

theorem horizon_quota (ht : test v P l=true) (hb : horizon v P l≤B) :
    bound v P≤quota B := by
  have hm : 0<v.1.toNat := by have := (test_positive ht).1;omega
  have hp := horizon_period ht hb
  have hh : P+2*v.1.toNat≤(B+2)*v.1.toNat := by rw [Nat.add_mul];omega
  have he := Nat.div_le_div_right (c:=4*v.1.toNat) hh
  rw [Nat.mul_div_mul_right _ _ hm] at he
  rw [bound,quota]
  omega

theorem horizon_start (ht : test v P l=true) (hb : horizon v P l≤B) :
    ∃ r, r∈starts B ∧ r∈orbit v P l ∧ circuit B r v.1.toNat=some (v,P) := by
  obtain ⟨j,hj,hg⟩ := test_accepted_phase ht
  have hl := (accepts_iff.mp hg).1
  have hr : climb P l j∈orbit v P l := orbit_mem.mpr ⟨j,hj,rfl⟩
  exact ⟨_,starts_iff.mpr ⟨Nat.le_trans hl (horizon_quota ht hb),horizon_pool ht hb hr⟩,
    hr,(test_cutoff (test_climb ht j).1).mpr (by rwa [horizon_phase ht])⟩

#print axioms circuit_pool
#print axioms horizon_pool
#print axioms horizon_period
#print axioms horizon_quota
#print axioms horizon_start

end LangtonsAnt.FreshPieces.Fold
