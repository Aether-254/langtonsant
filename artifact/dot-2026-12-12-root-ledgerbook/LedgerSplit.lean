import LedgerPolicy

/-!
# Reopening the ledger at a block boundary

The split drops one possible charge: the prefetched sites at the
first query of the second block become part of its free initial
contents. Miss counts are exactly additive across the same split.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (trace)
open Phase (outside)
noncomputable section

def later (A : Plan) (k : Nat) : Plan := fun i => A (k+i)

variable {s : State} {A : Plan} {n m i k : Nat}

theorem fits_left (h : Fits A m (k+n)) : Fits A m k :=
  fun i hi => h i (by omega)

theorem fits_right (h : Fits A m (k+n)) : Fits (later A k) m n :=
  fun i hi => h (k+i) (by omega)

theorem bill_shift (s : State) (A : Plan) (k i : Nat) :
    bill s A (k+i)=bill (run s k) (later A k) i := by
  simp only [bill,trace,later,←run_add] <;> rfl

theorem extra_shift (s : State) (A : Plan) (k i : Nat) :
    extra s A (k+(i+1))=extra (run s k) (later A k) (i+1) := by
  rw [←Nat.add_assoc,extra,extra]
  simp only [trace,later,←run_add,←Nat.add_assoc] <;> rfl

theorem failure_step (s : State) (A : Plan) (n : Nat) :
    failures s A (n+1) = failures s A n+(bill s A n).length := by
  rw [failures,collect_step,List.length_append]
  rfl

theorem paid_step (s : State) (A : Plan) (n : Nat) :
    importsPaid s A (n+1) = importsPaid s A n+(extra s A n).length := by
  rw [importsPaid,collect_step,List.length_append]
  rfl

theorem failure_add (s : State) (A : Plan) (k n : Nat) :
    failures s A (k+n)=failures s A k+failures (run s k) (later A k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,failure_step,ih,bill_shift,failure_step,Nat.add_assoc]

theorem paid_split (s : State) (A : Plan) (k n : Nat) :
    importsPaid s A k+importsPaid (run s k) (later A k) n ≤ importsPaid s A (k+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [←Nat.add_assoc,paid_step,paid_step,←Nat.add_assoc]
    apply Nat.add_le_add ih
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [extra_shift s A k n];exact Nat.le_refl _

theorem split_cost (s : State) (A : Plan) (k n : Nat) :
    charge s A k + charge (run s k) (later A k) n ≤ charge s A (k+n) := by
  unfold charge
  rw [failure_add]
  have := paid_split s A k n
  omega

theorem stationary (s : State) (B : List Point) (n : Nat) :
    Demand s (fun _ => B) n :=
  fun _ _ _ hp => List.mem_cons_of_mem _ hp

theorem stationary_cost (s : State) (B : List Point) (n : Nat) :
    failures s (fun _ => B) n=outside B s n := by
  unfold outside
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [failure_step,ih,Mouth.tally_end]
    by_cases hp : (run s n).pos∈B <;> simp [bill,trace,hp]

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
