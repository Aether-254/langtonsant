import LumenLift

/-!
# Finite input check for an actual one-mark launch

One list of query witnesses covers all of the old initial ink.
The level test includes every pre-read position before the record.
The receipt is checked on the unedited trajectory.
-/
namespace LangtonsAnt.Pigment.Melt
open Lumen Palette
open Buoy (place)
set_option maxHeartbeats 780000
variable {f : FiniteState} {o : Point} {n m : Nat} {r : Direction}

def old : FiniteState :=
  ⟨[(1,2),(1,3),(2,-1),(2,0),(2,2),(3,4),(4,-3),(4,-2),(4,3)],(4,-3),.south⟩
def target : Point := (8,4)
def edited : FiniteState := add old target
def visits : List Nat := [106,105,48,51,107,98,0,11,96]

def low (f : FiniteState) (r : Direction) (o : Point) : Nat → Bool
  | 0 => true
  | k+1 => low f r o k && decide (Bight.level r (f.run k).pos<Bight.level r o)

def inspect (f : FiniteState) (r : Direction) (o : Point) (n : Nat) (p : Point) :=
  decide (place r o p∈(f.run n).black) == decide (p∈starter.black)

def witness (f : FiniteState) (n : Nat) (p : Point) (k : Nat) :=
  decide (k<n ∧ (f.run k).pos=p)

def Audit :=
  radius old=4 ∧ old.black.Nodup ∧
  low old .north target 147=true ∧
  (old.run 146).pos=(7,4) ∧ (old.run 147).pos=target ∧
  rear.all (inspect old .north target 147)=true ∧
  old.black.all (fun p => visits.any (witness old 108 p))=true ∧
  (old.run 91).pos=(6,4)
instance : Decidable Audit := by unfold Audit;infer_instance

theorem past (l : low f r o n=true) :
    ∀ i<n, Bight.level r (run f.toState i).pos<Bight.level r o := by
  induction n with
  | zero => intro i h;omega
  | succ n ih =>
    rw [low,Bool.and_eq_true,decide_eq_true_eq] at l
    intro i h
    by_cases q : i=n
    · rw [q,←FiniteState.toState_run];exact l.2
    exact ih l.1 _ (by omega)

theorem flags (h : rear.all (inspect f r o n)=true) : Ready f n r o := by
  intro p m
  have e := List.all_eq_true.mp h _ m
  rw [inspect,beq_iff_eq] at e
  rw [Bight.view_bit,←FiniteState.toState_run]
  exact e

theorem covered {a : List Nat}
    (h : f.black.all (fun p => a.any (witness f n p))=true) :
    Ledger.Covered f n := by
  intro p m
  obtain ⟨i,_,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ m)
  rw [witness,decide_eq_true_eq] at q
  exact ⟨i,q.1,placed q.2⟩

theorem Audit.record (h : Audit) : Inlet.Record old.toState 147 .north target :=
  ⟨placed h.2.2.2.2.1,⟨146,rfl,placed h.2.2.2.1⟩,past h.2.2.1⟩

theorem Audit.high (h : Audit) : High old 147 .north target :=
  ⟨h.record,by rw [h.1];decide⟩

theorem Audit.seen (h : Audit) : Inlet.Seen old.toState 147 .north target :=
  ⟨91,by decide,placed h.2.2.2.2.2.2.2⟩

theorem Audit.ready (h : Audit) : Ready old 147 .north target :=
  flags h.2.2.2.2.2.1

theorem Audit.used (h : Audit) : Ledger.Covered old 108 :=
  covered h.2.2.2.2.2.2.1

#print axioms past
#print axioms flags
#print axioms covered
#print axioms Audit.record
#print axioms Audit.high
#print axioms Audit.seen
#print axioms Audit.ready
#print axioms Audit.used
end LangtonsAnt.Pigment.Melt
