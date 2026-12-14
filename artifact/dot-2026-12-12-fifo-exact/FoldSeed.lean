import FoldNecessary

/-!
# A candidate highway seed from the folded input alone

When the panel exits to the west, retain the actual board and place
the next east-facing head at the supplied height. Reconstructing this
board requires no control of the ant west of the cut: each excursion
is run in the whole plane, stopping on first exit or after P steps.
-/

namespace LangtonsAnt.FreshPieces.Fold

def returned : Nat → State → State
  | 0,s => s
  | n+1,s => if s.pos.1<0 then s else returned n (step s)

def launch (b : Board) (y : Int) : State := ⟨b,(0,y),.east⟩

def rebuild (P : Nat) : State → List Int → State
  | s,[] => s
  | s,y::ys => rebuild P (launch (returned P s).board y) ys

def seed (P : Nat) (ys : List Int) : State :=
  rebuild P (launch (fun _ => false) 0) ys

variable {s : State} {n t P : Nat} {ys : List Int}

private theorem run_step (s : State) (k : Nat) : run (step s) k=run s (k+1) := by
  have h : step s=run s 1 := rfl
  rw [h,←run_add,Nat.add_comm]

theorem returned_run (n : Nat) (s : State) :
    ∃ t, t≤n ∧ returned n s=run s t ∧ ∀ j, j<t → 0≤(run s j).pos.1 := by
  induction n generalizing s with
  | zero => exact ⟨0,Nat.le_refl _,rfl,by omega⟩
  | succ n ih =>
    by_cases hx : s.pos.1<0
    · exact ⟨0,Nat.zero_le _,by rw [returned,ite_eq_left hx];rfl,by omega⟩
    obtain ⟨t,ht,he,hj⟩ := ih (step s)
    refine ⟨t+1,by omega,by rw [returned,ite_eq_right hx,he,run_step],?_⟩
    rintro (_|j) hj'
    · exact Int.le_of_not_gt hx
    rw [←run_step]
    exact hj j (by omega)

theorem returned_at (hl : t≤n) (hx : (run s t).pos.1<0)
    (hp : ∀ j, j<t → 0≤(run s j).pos.1) : returned n s=run s t := by
  induction n generalizing t s with
  | zero => rw [show t=0 by omega];rfl
  | succ n ih =>
    cases t with
    | zero =>
      rw [returned,ite_eq_left (show s.pos.1<0 from hx)];rfl
    | succ t =>
      have h₀ : 0≤s.pos.1 := hp 0 (by omega)
      rw [returned,ite_eq_right (Int.not_lt_of_ge h₀),←run_step]
      exact ih (by omega) (by rw [run_step];exact hx)
        (fun j hj => by rw [run_step];exact hp (j+1) (by omega))

theorem rebuild_finite (hf : FiniteSupport s.board) (P : Nat) (ys : List Int) :
    FiniteSupport (rebuild P s ys).board := by
  induction ys generalizing s with
  | nil => exact hf
  | cons y ys ih =>
    obtain ⟨t,_,he,_⟩ := returned_run P s
    rw [rebuild,he]
    exact ih (finiteSupport_run s hf t)

theorem seed_finite (P : Nat) (ys : List Int) :
    FiniteSupport (seed P ys).board :=
  rebuild_finite (s:=launch (fun _ => false) 0) ⟨[],fun _ h => (Bool.false_ne_true h).elim⟩ P ys

private theorem rebuild_pose (b : Board) (y : Int) (P : Nat) (ys : List Int) :
    (rebuild P (launch b y) ys).pos.1=0 ∧ (rebuild P (launch b y) ys).dir=.east := by
  induction ys generalizing b y with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih => exact ih _ _

theorem seed_pose (P : Nat) (ys : List Int) :
    (seed P ys).pos.1=0 ∧ (seed P ys).dir=.east :=
  rebuild_pose _ _ _ _

#print axioms returned_run
#print axioms returned_at
#print axioms seed_finite
#print axioms seed_pose

end LangtonsAnt.FreshPieces.Fold
