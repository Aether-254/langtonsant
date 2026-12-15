import AdaptiveEdge

/-!
# Geometric patch cap

The two extreme entries have rank zero. After removing them the
coefficient of the remaining cap is multiplied by only 3^d. The
bound is additive in the number of listed sites, not multiplicative.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Cone (count)
open Phase (inside)
noncomputable section

variable {s : State} {n d r k K : Nat} {A : List Point} {p : Point}

theorem rank_le (hp : p∈A) : 2*rank A p+1 ≤ A.length := by
  have ht := Cone.disjoint (P:=fun z => weight p<weight z)
    (Q:=fun z => weight z<weight p) (R:=fun z => z≠p) A
    (by intro z hz he;subst z;omega) (by intro z hz he;subst z;omega)
    (by intro z hz;omega)
  have hu := Cone.cost (P:=fun z => z≠p) (R:=fun _ => True) hp trivial
    (by simp) (fun _ _ => trivial)
  have he : count A (fun _ => True)=A.length := by simp [count]
  unfold rank above below
  omega

def expense (d r : Nat) : Nat → Nat
  | 0 => r
  | k+1 => 2+3^d*expense d r k

theorem expense_bound (hd : 0<d) (r k : Nat) :
    expense d r k+1 ≤ (r+1)*3^(k*d) := by
  induction k with
  | zero => simp [expense]
  | succ k ih =>
    have ht := Nat.mul_le_mul_left (3^d) ih
    have hu := Nat.pow_le_pow_right (by decide : 0<3) hd
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^d) (r+1),←Nat.pow_add] at ht
    change 3≤3^d at hu
    rw [expense,Nat.succ_mul k,Nat.add_comm (k*d)]
    omega

private theorem plus (p : Point) (A : List Point) (s : State) (n : Nat) :
    inside (p::A) s n ≤ inside A s n + visits s n p := by
  unfold visits
  rw [Mouth.visits_eq]
  exact Mouth.tally_le (fun _ h => (List.mem_cons.mp h).symm) _ _

private theorem small (hc : A.length≤2)
    (h : ∀ p∈A, visits s n p ≤ K*3^(rank A p*d)+1) :
    inside A s n ≤ K*A.length+A.length := by
  have hv (p : Point) (hp : p∈A) : visits s n p ≤ K+1 := by
    have := rank_le hp
    simpa [show rank A p=0 by omega] using h p hp
  clear hc h
  induction A with
  | nil =>
    have hz : inside [] s n=0 :=
      Mouth.tally_empty (f:=fun p => p ∈ ([] : List Point)) (by simp) _ _
    simp [hz]
  | cons p xs ih =>
    have h₁ := ih (fun q hq => hv _ (List.mem_cons_of_mem _ hq))
    have h₂ := hv p (by simp)
    have h₃ := plus p xs s n
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem sum (hr : r≤2) (ha : A.length≤2*k+r)
    (h : ∀ p∈A, visits s n p ≤ K*3^(rank A p*d)+1) :
    inside A s n ≤ K*expense d r k+A.length := by
  induction k generalizing A K with
  | zero =>
    have := small (by omega : A.length≤2) h
    have := Nat.mul_le_mul_left K (by omega : A.length≤r)
    rw [expense]
    omega
  | succ k ih =>
    by_cases he : 2≤A.length
    · obtain ⟨p,q,B,hp,hpq,hh⟩ := extremes he
      obtain ⟨e₁,e₂,ek⟩ := edges hpq hh
      have hl := hp.length_eq
      rw [List.length_cons,List.length_cons] at hl
      have hb : inside A s n ≤ inside (p::q::B) s n :=
        Mouth.tally_mono (fun _ hu => hp.mem_iff.mp hu) _ _
      have hw (z : Point) (hz : z∈p::q::B) :
          visits s n z ≤ K*3^(rank (p::q::B) z*d)+1 := by
        rw [←perm_rank hp];exact h z (hp.mem_iff.mpr hz)
      have hv := hw p (by simp)
      have hu := hw q (by simp)
      simp only [e₁,e₂,Nat.zero_mul,Nat.pow_zero,Nat.mul_one] at hv hu
      have hc := ih (K:=K*3^d) (A:=B) (by omega) (by
        intro z hz
        apply Nat.le_trans (hw z (by simp [hz]))
        apply Nat.add_le_add_right
        rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_comm d,←Nat.succ_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (ek z hz))))
      have := plus p (q::B) s n
      have := plus q B s n
      rw [expense,Nat.mul_add,←Nat.mul_assoc]
      omega
    · have := small (by omega : A.length≤2) h
      have hz : A.length ≤ expense d r (k+1) := by rw [expense];omega
      have := Nat.mul_le_mul_left K hz
      omega

end
end LangtonsAnt.RangePower.Root.Adaptive
