import OrchidWalk

/-!
# A simple n-bit script has n discoveries and all its ones cost ink

This uses only positions queried for the n bits. The head reached
after the last write need not be new for the conclusion.
-/
namespace LangtonsAnt.Pigment.Orchid
open Ledger Fuse Scribe
set_option maxHeartbeats 1000000
variable {xs : List Bool} {p : Point} {d : Direction} {n : Nat} {s : State}

theorem final_pose (s : State) (n : Nat) :
    exit s.pos s.dir (tape s n)=((run s n).pos,(run s n).dir) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tape_step,exit,Nat.add_comm n 1,run_add]
    exact ih (step s)

theorem final_read (s : State) (n : Nat) :
    walk s.pos s.dir (tape s (n+1))=walk s.pos s.dir (tape s n)++[(run s n).pos] := by
  rw [Gloss.tape_succ,join,final_pose]
  rfl

theorem paid (h : (walk s.pos s.dir (tape s n)).Nodup) :
    Prism.span (tape s n)=n ∧ Prism.dark (tape s n)=(tape s n).count true := by
  rw [Prism.length,Prism.ink]
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [final_read,List.nodup_append] at h
    obtain ⟨e,u⟩ := ih h.1
    have f : First s n := fun i l => h.2.2 _ (covers s n l) _ (List.mem_cons_self ..)
    have b : online s n≠readColor s n ↔ readColor s n=true := by
      rw [hit_iff,Hit,and_iff_right f,f.untoggled]
    rw [Chronicle.advance,ite_eq_left (Chronicle.fresh_iff.mpr f),e,loss,u,
      Gloss.tape_succ,List.count_append]
    by_cases a : online s n=readColor s n
    · have y := Bool.eq_false_iff.mpr (fun g => b.mpr g a)
      simp [a,y]
    rw [ite_eq_right a,b.mp a]
    simp

theorem simple (h : (walk p d xs).Nodup) :
    Prism.span xs=xs.length ∧ Prism.dark xs=xs.count true := by
  obtain ⟨s,rfl,rfl,e⟩ := realization h
  have a := paid (s:=s) (n:=xs.length) (by rwa [e])
  rwa [e] at a

theorem admissible_simple {u d : Bool} (h : Admissible u d xs) :
    xs∈Prism.tree xs.length ∧ Prism.span xs=xs.length ∧ Prism.dark xs=xs.count true :=
  ⟨legal (h (0,0)).1,simple (h (0,0)).1⟩

#print axioms final_pose
#print axioms paid
#print axioms simple
#print axioms admissible_simple
end LangtonsAnt.Pigment.Orchid
