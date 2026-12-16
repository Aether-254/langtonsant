import SignKinkGuard

/-!
# Four steps backwards from the published 9976 state

Only a short local comparison is needed to locate the affine
start. The later raw colors come from the published blank tape.
-/

namespace LangtonsAnt.SignTrace.Kink
open Oblique.Clock (mark9976 landed9976 blank_formula)

def back (s : State) : State :=
  let q := move s.pos s.dir.right.right
  ⟨flip s.board q,q,turn (s.board q) s.dir⟩

theorem undo (s : State) : back (step s)=s := by
  have pos (q : Point) (d : Direction) : move (move q d) d.right.right=q := by
    cases d <;> apply Prod.ext <;> simp [move,Direction.right] <;> omega
  have turn' (b : Bool) (d : Direction) : turn (!b) (turn b d)=d := by
    cases b <;> cases d <;> rfl
  simp only [back,step,pos,flip_same,flip_twice,turn']

def rewind (s : State) : Nat → State
  | 0 => s
  | k+1 => back (rewind s k)

theorem rewind_run (s : State) (i k : Nat) (hi : k≤i) :
    rewind (run s i) k=run s (i-k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rewind,ih (by omega),show i-k=i-(k+1)+1 by omega,run_succ,undo]

def phase (j : Nat) := rewind mark9976.toState (4-j)

theorem phase_eq {j : Nat} (hj : j<5) : phase j=run blank (9972+j) := by
  rw [phase,landed9976,rewind_run _ _ _ (by omega),show 9976-(4-j)=9972+j by omega]

def first (j : Nat) : Bool := decide (2≤j)

def second (j : Nat) : Bool := decide (j=0 ∨ j=2 ∨ j=3)

def edge (j : Nat) : Prop :=
  if j=4 then (phase j).pos=(-14,10)
  else if j=3 then (phase j).pos=(-14,9)
  else West (phase j).pos

instance (j : Nat) : Decidable (edge j) := by
  unfold edge
  split
  · infer_instance
  split <;> infer_instance

set_option maxRecDepth 4000 in
theorem stage : ∀ j : Fin 5,
    edge j.val ∧ (phase j.val).board (phase j.val).pos=first j.val ∧
      certifiedColor (81+(99+j.val))=second j.val := by decide +kernel

theorem views {j : Nat} (hj : j<5) :
    readColor blank (9972+j)=first j ∧ readColor blank (9972+j+104)=second j := by
  obtain ⟨_,hh,hs⟩ := stage ⟨j,hj⟩
  rw [readColor,←phase_eq hj,show 9972+j+104=9977+(99+j) by omega,
    blank_formula,standardColor_eq_certifiedColor]
  exact ⟨hh,hs⟩

def reference (r j : Nat) : Bool :=
  if j=4 then true else if j=3 then decide (r<7) else false

theorem recorded {r j : Nat} (hr : r<8) (hj : j<5) :
    (seed r).board (run blank (9972+j)).pos=reference r j := by
  have he : edge j := (stage ⟨j,hj⟩).1
  rw [←phase_eq hj]
  unfold edge at he
  unfold reference
  split
  · rename_i hh
    rw [ite_eq_left hh] at he
    rw [he]
    exact (boundary hr).1
  rename_i hh
  rw [ite_eq_right hh] at he
  split
  · rename_i hd
    rw [ite_eq_left hd] at he
    rw [he]
    exact (boundary hr).2
  rename_i hd
  rw [ite_eq_right hd] at he
  exact clear hr he

end LangtonsAnt.SignTrace.Kink
