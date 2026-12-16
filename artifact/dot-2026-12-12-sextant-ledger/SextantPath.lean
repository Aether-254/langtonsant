import SluiceRead
import SextantCharts

/-!
# Applying the checksum to an actual fresh record

The finite horizon comes directly from the horizontal distance to
the origin at the record, without an eventual-support argument.
-/
namespace LangtonsAnt.Pigment.Sextant
open Sluice
set_option maxHeartbeats 830000
variable {s : State} {n t : Nat}

theorem actual (e : Fresh s n) : Ledger (histogram s n) (upperHits s n) := by
  refine ⟨e.upper,e.fixed,e.three,e.list,?_⟩
  intro i
  unfold half
  by_cases h : i=2
  · subst i
    rw [ite_eq_left rfl,show (2-1:Int)=1 by rfl,charge]
    have u : upperHits s n 2≤1 := e.upper 2
    have p : upperHits s n 1=1 := e.fixed
    have x : histogram s n 2=3 ↔ upperHits s n 2=0 := e.three
    have v : histogram s n 2=2 ∨ histogram s n 2=3 ∨ histogram s n 2=5 := e.list
    split <;> omega
  rw [ite_eq_right h,←row_sum e h]
  omega

theorem travel (s : State) (t : Nat) :
    s.pos.1-t≤(run s t).pos.1 ∧ (run s t).pos.1≤s.pos.1+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Inlet.move_into s t]
    cases d : (run s (t+1)).dir <;> simp only [move] <;> omega

theorem horizontal (e : Fresh s n) (i : Int) (v : 0<histogram s n i) :
    -((n+3:Nat):Int)≤i ∧ i≤((n+3:Nat):Int) := by
  obtain ⟨j,b,u⟩ := positive.mp v
  have h := travel (run s j) (n+3-j)
  rw [←run_add,show j+(n+3-j)=n+3 by omega,e.origin,u] at h
  simp only [Q] at h
  omega

theorem calibrated (e : Fresh s n) :
    Chart (histogram s n) (upperHits s n) (n+3) := by
  refine ⟨actual e,by omega,?_⟩
  intro i h
  apply Nat.eq_zero_of_not_pos
  intro b
  have w := horizontal e i b
  omega

theorem parity (e : Fresh s n) (i : Int) :
    (run s (n+3)).board (Q i)=true ↔ histogram s n i%2=1 := by
  have x := e.balance i
  unfold histogram
  have h := congrArg (fun k : Nat => k%2) x
  rw [show 4*debit s i n=2*(2*debit s i n) by omega,
    Nat.add_mul_mod_self_left,Nat.mul_mod_right] at h
  unfold bit at h
  by_cases v : (run s (n+3)).board (Q i)=true
  · rw [ite_eq_left v] at h
    exact iff_of_true v (by omega)
  rw [ite_eq_right v] at h
  exact iff_of_false v (by omega)

#print axioms actual
#print axioms travel
#print axioms horizontal
#print axioms calibrated
#print axioms parity
end LangtonsAnt.Pigment.Sextant
