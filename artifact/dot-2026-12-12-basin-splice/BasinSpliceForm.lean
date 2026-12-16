import BasinGapReport

/-!
# A single delay in a chain of downward steps

One column in each period uses six moves and exits one row higher;
all other columns use two moves and exit one row lower. This file
only sets the timetable. The physical verification follows separately.
-/
namespace LangtonsAnt.Basin.Splice

def event (m : Nat) := Ford.Weave.block m 1

def height (m : Nat) := Ford.Weave.level (event m)

def duration (m j : Nat) := if event m j then 6 else 2

def clock (m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => clock m j + duration m j

def period (m : Nat) := 2*m+4

def drift (m : Nat) : Point := (m,2-(m:Int))

variable {m j : Nat}

theorem first (m : Nat) : event m 0=true := by simp [event,Ford.Weave.block]

theorem next (hm : 2≤m) (h : event m j=true) : event m (j+1)=false := by
  simp only [event,Ford.Weave.block,decide_eq_true_eq] at h
  rw [event,Ford.Weave.block,Nat.add_mod,show j%m=0 by omega,Nat.zero_add,
    Nat.mod_eq_of_lt (by omega : 1<m),Nat.mod_eq_of_lt (by omega : 1<m)]
  rfl

theorem short (hj : 0<j) (hj' : j<m) : event m j=false := by
  simp [event,Ford.Weave.block,Nat.mod_eq_of_lt hj',Nat.ne_of_gt hj]

theorem high (h : event m j=true) : height m (j+1)=height m j+1 := by
  simp [height,Ford.Weave.level,h]

theorem low (h : event m j=false) : height m (j+1)=height m j-1 := by
  simp [height,Ford.Weave.level,h]
  omega

theorem again (m j : Nat) : event m (j+m)=event m j :=
  Ford.Weave.repeats m 1 j

theorem shift (hm : 2≤m) (j : Nat) : height m (j+m)=height m j+(2-(m:Int)) := by
  unfold height event
  rw [(Ford.Weave.repeats m 1).height,Ford.Weave.altitude _ _ (Nat.le_refl _)]
  omega

theorem interval (m j : Nat) : 2≤duration m j ∧ duration m j≤6 := by
  unfold duration; split <;> omega

theorem before (hj : j≤m) : clock m j=2*j+if j=0 then 0 else 4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [clock,ih (by omega),duration]
    by_cases h0 : j=0
    · subst j; simp [first]
    rw [short (by omega) hj]
    simp [h0]
    omega

theorem beat (hm : 2≤m) (j : Nat) : clock m (j+m)=clock m j+period m := by
  induction j with
  | zero => rw [Nat.zero_add,before (Nat.le_refl _),clock,period];split <;> omega
  | succ j ih =>
    rw [show j.succ+m=j+m+1 by omega,clock,ih,clock]
    unfold duration
    rw [again]
    omega

theorem multiple (hm : 2≤m) (k : Nat) : clock m (m*k)=period m*k := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.mul_zero];rfl
  | succ k ih => rw [Nat.mul_succ,beat hm,ih,Nat.mul_succ]

theorem cover (m n : Nat) : ∃ j r, r<duration m j ∧ n=clock m j+r := by
  induction n with
  | zero => exact ⟨0,0,by have := interval m 0;omega,rfl⟩
  | succ n ih =>
    obtain ⟨j,r,hr,rfl⟩ := ih
    by_cases h : r+1=duration m j
    · exact ⟨j+1,0,by have := interval m (j+1);omega,by rw [clock];omega⟩
    · exact ⟨j,r+1,by omega,rfl⟩

theorem size (hm : 2≤m) : peak (drift m)=m := by
  simp only [peak,drift]
  omega

end LangtonsAnt.Basin.Splice
