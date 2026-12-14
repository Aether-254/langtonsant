import FoldRace

/-!
# Certifying every race outcome

A finite meeting is conclusive at any traversal cap, even when
the two walkers do not meet at the initial list. A dead index is
the first local failure. Only an inconclusive run can need a larger
cap, and no such run reaches the short-list deadline.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

variable {B i c : Nat} {l : List Int}

theorem chase_pending (h : chase B l c=.pending) :
    c<deadline B ∧ Passing B l (2*c) ∧ ∀ k, 0<k → k≤c → ¬Meet B l k := by
  have hh := chase_correct B l c
  rw [h,Correct,Nat.zero_add] at hh
  refine ⟨?_,hh⟩
  apply Nat.lt_of_not_ge
  intro he
  have hp : Passing B l (2*deadline B) := fun j hj => hh.1 j (by omega)
  obtain ⟨k,hk,hc,hm⟩ := hp.rendezvous
  exact hh.2 k hk (by omega) hm

theorem chase_dead (h : chase B l c=.dead i) :
    ¬Productive B l ∧ i<2*c ∧ Passing B l i ∧ live B (climb B l i)=false := by
  have hh := chase_correct B l c
  rw [h,Correct,Nat.zero_add] at hh
  refine ⟨?_,hh.2⟩
  intro hp
  exact Bool.false_ne_true (hh.2.2.2.symm.trans (hp i))

theorem chase_met (h : chase B l c=.met i) :
    Productive B l ∧ 0<i ∧ i≤c ∧ Meet B l i ∧
      ∀ k, 0<k → k<i → ¬Meet B l k := by
  have hh := chase_correct B l c
  rw [h,Correct,Nat.zero_add] at hh
  obtain ⟨hi,hc,hp,he,hmin⟩ := hh
  exact ⟨hp.meet hi he,hi,hc,he,hmin⟩

theorem chase_met_iff (hc : deadline B≤c) :
    (∃ i, chase B l c=.met i) ↔ Productive B l := by
  refine ⟨fun ⟨_,h⟩ => (chase_met h).1,?_⟩
  intro h
  cases he : chase B l c with
  | pending => exact (Nat.not_lt_of_ge hc (chase_pending he).1).elim
  | dead i => exact ((chase_dead he).1 h).elim
  | met i => exact ⟨i,rfl⟩

theorem chase_dead_iff (hc : deadline B≤c) :
    (∃ i, chase B l c=.dead i) ↔ ¬Productive B l := by
  refine ⟨fun ⟨_,h⟩ => (chase_dead h).1,?_⟩
  intro h
  cases he : chase B l c with
  | pending => exact (Nat.not_lt_of_ge hc (chase_pending he).1).elim
  | dead i => exact ⟨i,rfl⟩
  | met i => exact (h (chase_met he).1).elim

theorem chase_cutoff (hc : deadline B≤c) {v : Point} {P : Nat}
    (ht : test v P l=true) :
    (∃ i, chase B l c=.met i) ↔ horizon v P l≤B := by
  rw [chase_met_iff hc,test_productive_iff ht]

#print axioms chase_pending
#print axioms chase_dead
#print axioms chase_met
#print axioms chase_met_iff
#print axioms chase_dead_iff
#print axioms chase_cutoff

end LangtonsAnt.FreshPieces.Fold.Code
