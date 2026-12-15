import BookExact
import TimeReversal

/-!
# Reversing a half-open window of queries

Move one step after the time-reversal map. Its board then equals
the endpoint board, with no additional flip. The starting head
is placed over the final queried position, not the terminal pose.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open TimeReversal
open scoped Classical
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen_mem seen_nodup)

def turnBack (s : State) := step (reverseC s)

theorem board (s : State) : (turnBack s).board=s.board := by
  rw [turnBack,step_reverseC]

theorem unwind (s : State) (n : Nat) :
    run (turnBack (run s n)) n=turnBack s := by
  have h := run_reverseC_run s 0 n
  rw [Nat.zero_add,run_zero] at h
  change run (run (reverseC (run s n)) 1) n=step (reverseC s)
  rw [←run_add,Nat.add_comm,run_succ,h]

theorem point (s : State) {i n : Nat} (hi : i<n) :
    trace (turnBack (run s n)) i=trace s (n-1-i) := by
  have h := run_reverseC_run s (n-1-i) (1+i)
  rw [show n-1-i+(1+i)=n by omega,run_add] at h
  have hp := congrArg State.pos h
  exact hp

variable {s : State} {A : List Point} {n : Nat}

theorem reverse_cover (h : Covers s n A) : Covers (turnBack (run s n)) n A := by
  intro i hi
  rw [point s hi]
  exact h _ (by omega)

theorem cover_iff : Covers (turnBack (run s n)) n A ↔ Covers s n A := by
  refine ⟨?_,reverse_cover⟩
  intro h i hi
  have hh := h (n-1-i) (by omega)
  rwa [point s (by omega : n-1-i<n),show n-1-(n-1-i)=i by omega] at hh

theorem covered (h : Covers s n A) : rangeSize s n≤A.length := by
  apply (seen_nodup (trace s) n).length_le_of_subset
  intro p hp
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
  exact h i hi

theorem same_range (s : State) (n : Nat) :
    rangeSize (turnBack (run s n)) n = rangeSize s n :=
  Nat.le_antisymm (covered (reverse_cover (seen_cover s n)))
    (covered (cover_iff.mp (seen_cover _ _)))

theorem same_tally (P : Point → Prop) (s : State) (n : Nat) :
    Mouth.tally P (turnBack (run s n)) n=Mouth.tally P s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Mouth.tally_step,Mouth.tally_end,run_succ,turnBack,step_reverseC_step]
    exact congrArg (fun k => k+(if P (run s n).pos then 1 else 0)) ih

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints
