import CalyxAbide
import PrismTree
import GlossAfter

/-!
# Physical tapes satisfy every local return test
-/
namespace LangtonsAnt.Pigment.Calyx
open Ledger Orchid
set_option maxHeartbeats 1000000
variable {xs ys zs : List Bool} {n : Nat}

def Real (xs : List Bool) := xs∈Prism.tree xs.length

theorem split_real (h : Real (xs++ys)) : Real xs ∧ Real ys := by
  obtain ⟨s,t⟩ := Prism.tree_iff.mp h
  rw [List.length_append,Gloss.split_tape] at t
  have e : (tape s xs.length).length=xs.length := by simp [tape]
  exact ⟨Prism.tree_iff.mpr ⟨s,List.append_inj_left t e⟩,
    Prism.tree_iff.mpr ⟨_,List.append_inj_right t e⟩⟩

theorem arrived (s : State) (n : Nat) :
    (run s n).pos=(exit s.pos s.dir (tape s n)).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tape_step,exit,Nat.add_comm,run_add]
    exact ih (step s)

theorem untouched (s : State) (n : Nat) (p : Point)
    (h : p∉walk s.pos s.dir (tape s n)) : (run s n).board p=s.board p := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tape_step,walk,List.mem_cons] at h
    rw [Nat.add_comm,run_add]
    exact (ih (step s) (fun m => h (.inr m))).trans
      (flip_other _ (fun m => h (.inl m)))

theorem returned {x : Bool} (h : Real (x::(ys++[x]))) : closes x ys=false := by
  let s := (model (x::(ys++[x]))).toState
  have a : tape s (ys.length+1+1)=x::(ys++[x]) := by
    have v := (Gloss.sound h).1
    rw [List.length_cons,List.length_append] at v
    exact v
  rw [tape_step,Gloss.tape_succ] at a
  obtain ⟨e,t⟩ := List.cons.inj a
  have t' := List.append_inj_left' t rfl
  have k := (List.cons.inj (List.append_inj_right' t rfl)).1
  have j : (step s).dir=turn x .north := by
    change turn (s.board s.pos) .north=_
    rw [e]
  have i : (step s).pos=move (0,0) (turn x .north) :=
    congrArg (move (0,0)) j
  apply Bool.eq_false_iff.mpr
  intro b
  obtain ⟨l,r⟩ := of_decide_eq_true b
  have z := arrived (step s) ys.length
  rw [t',i,j,l] at z
  have u := untouched (step s) ys.length (0,0) (by rw [t',i,j];exact r)
  unfold readColor at k
  rw [z,u] at k
  change flip s.board s.pos s.pos=x at k
  rw [flip_same,e] at k
  cases x <;> contradiction

theorem no_circle (h : Real xs) : circle xs=false := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,circle,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨e,v⟩
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp e
    rw [List.dropLast_concat,returned h] at v
    contradiction

theorem physical (h : xs∈Prism.tree n) : Sound xs := by
  have t : Real xs := by unfold Real; rw [Prism.width h];exact h
  rintro a b c rfl
  exact no_circle (split_real (split_real t).1).2

#print axioms split_real
#print axioms arrived
#print axioms untouched
#print axioms returned
#print axioms physical
end LangtonsAnt.Pigment.Calyx
