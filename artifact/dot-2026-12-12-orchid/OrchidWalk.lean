import OrchidBare
import PrismTree

/-!
# Simple turn scripts and guarded joins

A script visits the sites at which its bits are read. The final
arrival is deliberately not on the list. A simple script can always
be realized on some board, hence is also in the finite dictionary.
-/
namespace LangtonsAnt.Pigment.Orchid
open Ledger Fuse
set_option maxHeartbeats 0
variable {xs ys : List Bool} {p q : Point} {d : Direction}

theorem covers (s : State) (n : Nat) {i : Nat} (h : i<n) :
    (run s i).pos∈walk s.pos s.dir (tape s n) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    rw [tape_step,walk]
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i =>
      rw [Nat.add_comm,run_add]
      exact List.mem_cons_of_mem _ (ih (step s) (by omega))

theorem realization (a : (walk p d xs).Nodup) :
    ∃ s : State, s.pos=p ∧ s.dir=d ∧ tape s xs.length=xs := by
  induction xs generalizing p d with
  | nil => exact ⟨⟨fun _ => false,p,d⟩,rfl,rfl,rfl⟩
  | cons b xs ih =>
    rw [walk,List.nodup_cons] at a
    obtain ⟨t,h,g,e⟩ := ih a.2
    let s : State := ⟨fun q => if q=p then b else t.board q,p,d⟩
    have c : s.board s.pos=b := ite_eq_left rfl
    have u : (step s).pos=t.pos := by
      change move p (turn (s.board s.pos) d)=_
      rw [c,h]
    have v : (step s).dir=t.dir := by
      change turn (s.board s.pos) d=_
      rw [c,g]
    have w : Same (step s) t xs.length := by
      apply (cylinder u v).mpr
      intro i l
      have z := covers t xs.length l
      rw [h,g,e] at z
      have m : (run t i).pos≠p := fun r => a.1 (r ▸ z)
      change flip s.board p (run t i).pos=_
      rw [flip_other _ m]
      exact ite_eq_right m
    exact ⟨s,rfl,rfl,by rw [List.length_cons,tape_step,c,tape_eq.mpr w,e]⟩

theorem legal (a : (walk p d xs).Nodup) : xs∈Prism.tree xs.length := by
  obtain ⟨s,_,_,e⟩ := realization a
  exact Prism.tree_iff.mpr ⟨s,e⟩

#print axioms realization
#print axioms legal
end LangtonsAnt.Pigment.Orchid
