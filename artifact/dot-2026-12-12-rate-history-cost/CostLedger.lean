import CostMarks

/-!
# Arbitrary observers cost at least the lost marks; enlargements lose exactly
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

def tick (b : Bool) : Nat := if b then 1 else 0

variable {s : State} {p q z : Box} {T n : Nat}

theorem tally_step (s : State) (z : Box) (T n : Nat) :
    tally s z T (n+1)=tally s z T n+tick (bit s z (T+n)) := by
  rw [tally_add]
  have ht : tally s z (T+n) 1=tick (bit s z (T+n)) := by
    cases e : bit s z (T+n) <;> simp [tally,marks,e,tick,List.range_succ]
  rw [ht]

theorem lose (s : State) (p z : Box) (T n : Nat) :
    tally s z T n≤tally s p T n+(defects s p z T n).length := by
  induction n with
  | zero => simp [tally,marks]
  | succ n ih =>
    rw [tally_step,tally_step,step_count]
    cases bit s p (T+n) <;> cases bit s z (T+n) <;>
      simp [tick,charge] <;> omega

theorem lose_exact (s : State) (h : Covers p z) (T n : Nat) :
    tally s z T n=tally s p T n+(defects s p z T n).length := by
  induction n with
  | zero => simp [tally,marks,defects]
  | succ n ih =>
    rw [tally_step,tally_step,step_count]
    have ht := Fit.keep s h (T+n)
    cases hp : bit s p (T+n) <;> cases hz : bit s z (T+n) <;>
      simp [tick,charge,hp,hz] at ht ⊢ <;> omega

theorem relative (s : State) (p z : Box) (T n : Nat) :
    tally s z T n≤tally s p T n+gap p z :=
  Nat.le_trans (lose s p z T n) (Nat.add_le_add_left (bound s p z T n) _)

private theorem split_axis {a b c d e f : Int}
    (h : a≤c ∧ d≤b) (g : c≤e ∧ f≤d) :
    apart a b e f=apart a b c d+apart c d e f := by
  unfold apart;omega

theorem add_gap (hp : Covers p q) (hq : Covers q z) :
    gap p z=gap p q+gap q z := by
  unfold gap
  rw [split_axis hp.1 hq.1,split_axis hp.2 hq.2]
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.tally_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.lose
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.lose_exact
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.relative
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.add_gap
