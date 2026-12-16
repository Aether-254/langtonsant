import SillPivot

/-!
# A protected receiver with a finite rim

The indices are measured from the launch query, starting at zero.
Numerical witnesses can be split at explicitly given checkpoints;
equality of the *entire* finite state is checked at each splice.
-/
namespace LangtonsAnt.Pigment.Harbor
open Sill (On)
set_option maxHeartbeats 860000
variable {f g h : FiniteState} {s : State} {p : Point} {k a n m : Nat}

def pair : List Point := [(1,0),(2,4)]
def starter : FiniteState := ⟨(0,0)::pair,(0,0),.east⟩

def Row (k : Nat) (p : Point) :=
  if k=0 ∨ k=100 then p=(0,0)
  else if k=6 then p=(1,-1)
  else if k=92 then p=(-2,2)
  else 0<weight p

instance (k : Nat) (p : Point) : Decidable (Row k p) := by
  unfold Row;infer_instance

def Guard (k : Nat) (p : Point) :=
  Row k p ∧ (k<3 → p≠(1,0)) ∧ (k=3 → p=(1,0)) ∧
    (k<36 → p≠(2,4)) ∧ (k=36 → p=(2,4))

instance (k : Nat) (p : Point) : Decidable (Guard k p) := by
  unfold Guard;infer_instance

def scan (f : FiniteState) (a : Nat) : Nat → Bool
  | 0 => true
  | j+1 => scan f a j && decide (Guard (a+j) (f.run j).pos)

def Verify (f g : FiniteState) (a n : Nat) :=
  scan f a n=true ∧ f.run n=g

instance (f g : FiniteState) (a n : Nat) : Decidable (Verify f g a n) := by
  unfold Verify;infer_instance

theorem scan_ok (v : scan f a n=true) :
    ∀ j<n, Guard (a+j) (run f.toState j).pos := by
  induction n with
  | zero => intro j b;omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at v
    intro j l
    by_cases b : j=n
    · rw [b,←FiniteState.toState_run];exact v.2
    exact ih v.1 j (by omega)

structure Segment (f g : FiniteState) (a n : Nat) : Prop where
  through : ∀ j<n, Guard (a+j) (run f.toState j).pos
  out : run f.toState n=g.toState

theorem Verify.ok (v : Verify f g a n) : Segment f g a n :=
  ⟨scan_ok v.1,by rw [←FiniteState.toState_run,v.2]⟩

theorem Segment.append (u : Segment f g a n) (v : Segment g h (a+n) m) :
    Segment f h a (n+m) := by
  refine ⟨?_,by rw [run_add,u.out,v.out]⟩
  intro j l
  by_cases b : j<n
  · exact u.through _ b
  obtain ⟨i,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt b)
  rw [run_add,u.out,←Nat.add_assoc]
  exact v.through i (by omega)

def Latch (g : FiniteState) :=
  g.pos=(12,9) ∧ g.dir=.north ∧ Keel.latch g=true

instance (g : FiniteState) : Decidable (Latch g) := by unfold Latch;infer_instance

def Probe := ∃ g, Segment starter g 0 993 ∧ Latch g

#print axioms scan_ok
#print axioms Verify.ok
#print axioms Segment.append
end LangtonsAnt.Pigment.Harbor
