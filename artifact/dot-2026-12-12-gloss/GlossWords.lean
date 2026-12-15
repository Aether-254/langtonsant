import GlossBranch
import ScribeMinimax

/-!
# Branching on unanticipated colors

The size cap measures initial ink, not ink at observation time.
On a physical color tape the budget consumed is the predictor's loss.
-/
namespace LangtonsAnt.Pigment.Gloss
open Ledger Scribe
set_option maxHeartbeats 0
variable {n C : Nat} {a : List Bool → Bool} {xs : List Bool} {b z : Bool}
  {words : List (List Bool)}

theorem ending : xs++[b]∈words.map (grow a z) ↔
    xs∈words ∧ b=(if z then !(a xs) else a xs) := by
  constructor
  · intro p
    obtain ⟨ys,m,e⟩ := List.mem_map.mp p
    obtain ⟨rfl,w⟩ := last_eq.mp e
    exact ⟨m,w.symm⟩
  rintro ⟨m,rfl⟩
  exact List.mem_map.mpr ⟨xs,m,rfl⟩

theorem tape_succ (s : State) (n : Nat) :
    tape s (n+1)=tape s n ++ [readColor s n] := by
  simp [tape,List.range_succ]

theorem mem_tape (s : State) (n C : Nat) :
    tape s n ∈ book guess n C ↔ loss online s n≤C := by
  induction n generalizing C with
  | zero => simp [book,tape,loss]
  | succ n ih =>
    rw [tape_succ,loss,online]
    cases C with
    | zero =>
      rw [book,ending,ih]
      cases r : readColor s n <;> cases p : guess (tape s n) <;> simp
    | succ c =>
      rw [book,List.mem_append,ending,ending,ih,ih]
      cases r : readColor s n <;> cases p : guess (tape s n) <;> simp

theorem true_le (h : xs∈book (fun _ => false) n C) : xs.count true≤C := by
  induction n generalizing C xs with
  | zero => simp only [book,List.mem_singleton] at h; simp [h]
  | succ n ih =>
    cases C with
    | zero =>
      rw [book] at h
      obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h
      simpa [grow,List.count_append] using ih m
    | succ c =>
      rw [book] at h
      rcases List.mem_append.mp h with h|h <;>
        obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h <;>
          simpa [grow,List.count_append] using ih m

#print axioms mem_tape
#print axioms true_le
end LangtonsAnt.Pigment.Gloss
