import AdaptivePick

/-!
# Exact finite-horizon search

Branch only on the color of a site that has not been queried yet.
The patch may be selected retrospectively at the end of any prefix.
Restoring a completed branch proves the converse direction.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)

variable {W : List Point} {m a b K N : Nat} {x : Partial}

def explore (m a b K : Nat) : Nat → List Point → Partial → Bool
  | 0, W, _ => alarm m a b K W
  | N+1, W, x => alarm m a b K W || fork (x.board x.pos) (fun c =>
      explore m a b K N (x.pos::W) (x.advance c))

theorem explore_iff :
    explore m a b K N W x=true ↔ ∃ s, x.Extends s ∧
      ∃ A, A.length≤m ∧ ∃ t≤N, b*(W.length+t)+K < a*(hits W A+inside A s t) := by
  induction N generalizing W x with
  | zero =>
    rw [explore,alarm_iff]
    constructor
    · rintro ⟨A,ha,hv⟩
      obtain ⟨s,hs⟩ := x.completion
      exact ⟨s,hs,A,ha,0,Nat.zero_le _,hv⟩
    · rintro ⟨s,_,A,ha,t,ht,hv⟩
      rw [show t=0 by omega] at hv
      exact ⟨A,ha,hv⟩
  | succ N ih =>
    rw [explore,Bool.or_eq_true,fork_iff]
    constructor
    · rintro (he|⟨c,hc,he⟩)
      · obtain ⟨A,ha,hv⟩ := alarm_iff.mp he
        obtain ⟨s,hs⟩ := x.completion
        exact ⟨s,hs,A,ha,0,Nat.zero_le _,hv⟩
      · obtain ⟨u,hx,A,ha,t,ht,hv⟩ := ih.mp he
        obtain ⟨s,hs,_,hu⟩ := Partial.restore hc hx
        refine ⟨s,hs,A,ha,t+1,by omega,?_⟩
        rw [hs.1,←hu,advance,List.length_cons,show W.length+1+t=W.length+(t+1) by omega] at hv
        exact hv
    · rintro ⟨s,hs,A,ha,_|t,ht,hv⟩
      · exact Or.inl (alarm_iff.mpr ⟨A,ha,hv⟩)
      · refine Or.inr ⟨_,hs.forward.1,ih.mpr ⟨_,hs.forward.2,A,ha,t,by omega,?_⟩⟩
        rw [hs.1,advance,List.length_cons,show W.length+1+t=W.length+(t+1) by omega]
        exact hv

end LangtonsAnt.RangePower.Root.Adaptive
