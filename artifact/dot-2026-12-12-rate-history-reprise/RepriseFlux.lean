import RepriseTail

/-!
# A telescoping identity for every transient P-shift discrepancy
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost

/-- Count P-shift disagreements on departures j,...,j+n−1. -/
def turns (w : Nat → Bool) (P j n : Nat) :=
  marks (fun i => w (j+i) != w (j+i+P)) n

def panel (w : Nat → Bool) (P j : Nat) := marks (dropAt w j) P

variable {w : Nat → Bool} {U P j : Nat}

private theorem first (w : Nat → Bool) : marks w 1=tick (w 0) := by
  cases e : w 0 <;> simp [marks,List.range_succ,e,tick]

theorem panel_step (w : Nat → Bool) (P j : Nat) :
    panel w P j+tick (w (j+P))=tick (w j)+panel w P (j+1) := by
  have h := marks_add (dropAt w j) P 1
  rw [first,Nat.add_zero,Nat.add_comm P 1,marks_add,first] at h
  have he : (fun i => dropAt w j (1+i))=dropAt w (j+1) := by
    funext i;dsimp only [dropAt];rw [Nat.add_assoc]
  rw [he] at h
  simpa only [panel,dropAt,Nat.add_zero] using h.symm

theorem turns_step (w : Nat → Bool) (P j n : Nat) :
    turns w P j (n+1)=turns w P j n+tick (w (j+n) != w (j+n+P)) := by
  unfold turns
  rw [marks_add,first,Nat.add_zero]

theorem Delay.flux (h : Delay w U P) (hj : U≤j) (n : Nat) :
    turns w P j n+panel w P j=panel w P (j+n) := by
  induction n with
  | zero => simp [turns,marks]
  | succ n ih =>
    have hp := panel_step w P (j+n)
    have he := h.persist (i:=j+n) (by omega)
    rw [turns_step,←Nat.add_assoc j n 1]
    cases hx : w (j+n) <;> cases hy : w (j+n+P) <;>
      simp only [hx,hy] at he hp <;> simp [tick] at he hp ⊢ <;> omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.panel_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.turns_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.flux
