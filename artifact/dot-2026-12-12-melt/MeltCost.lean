import MeltTest

/-!
# The price jump at a first query

This argument works for any high record and does not require
a template. It uses the hypothesis that all old ink was active
before the proposed edit's first query.
-/
namespace LangtonsAnt.Pigment.Melt
open Lumen Ledger Strata
set_option maxHeartbeats 810000
variable {f : FiniteState} {t n : Nat} {r : Direction} {o : Point}

theorem bill (d : f.black.Nodup) (u : Covered f n) :
    price (trace f) n=f.black.length := by
  let g := board (trace f) n
  have w : Fuse.Same g.toState f.toState n := (least f n).1
  have v : g.black.length≤f.black.length := (least f n).2.1
  have e := u.forecast d v w
  have a : Quay.Live f := ⟨d,n,u⟩
  apply Nat.le_antisymm v
  apply Nat.le_of_not_lt
  intro k
  exact a.min.2 _ k ⟨g,Nat.le_refl _,funext e⟩

theorem first (a : High f t r o) :
    (run (add f o).toState t).pos=o ∧ ∀ i<t, (run (add f o).toState i).pos≠o := by
  refine ⟨(a.invisible.pose (Nat.le_refl _)).1.trans a.record.endAt,?_⟩
  intro i k v
  rw [(a.invisible.pose (Nat.le_of_lt k)).1] at v
  have h := a.record.past i k
  rw [v] at h;omega

theorem fresh (a : High f t r o) (d : f.black.Nodup) :
    (add f o).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,by simp,?_⟩
  intro p m q v h
  exact a.old ((h.trans (List.mem_singleton.mp v)) ▸ m)

theorem used (a : High f t r o) (u : Covered f t) :
    Covered (add f o) (t+1) ∧ ¬Covered (add f o) t := by
  constructor
  · intro p m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨i,l,w⟩ := u p h
      exact ⟨i,by omega,(a.invisible.pose (Nat.le_of_lt l)).1.trans w⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨t,by omega,(first a).1⟩
  intro b
  obtain ⟨i,l,w⟩ := b o (List.mem_append_right _ (List.mem_cons_self ..))
  exact (first a).2 i l w

theorem prices (a : High f t r o) (d : f.black.Nodup) (u : Covered f t) :
    price (trace f) t=f.black.length ∧
    price (trace (add f o)) t=f.black.length ∧
    price (trace (add f o)) (t+1)=f.black.length+1 ∧
    Minimal f.black.length (trace f) ∧ Minimal (f.black.length+1) (trace (add f o)) := by
  have y := fresh a d
  have z := (used a u).1
  have m : Quay.Live f := ⟨d,t,u⟩
  have k : Quay.Live (add f o) := ⟨y,t+1,z⟩
  have e : (add f o).black.length=f.black.length+1 := by simp [add]
  refine ⟨bill d u,?_,(bill y z).trans e,m.min,e ▸ k.min⟩
  have q : word (trace (add f o)) t=word (trace f) t := word_eq.mpr a.invisible.reads
  rw [price,board,q]
  exact bill d u

#print axioms bill
#print axioms first
#print axioms fresh
#print axioms used
#print axioms prices
end LangtonsAnt.Pigment.Melt
