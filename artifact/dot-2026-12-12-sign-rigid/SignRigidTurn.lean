import SignTraceLimit
import FreshPhases

/-!
# Reading information in two short coincidence probes

A four-step return inspects only the last three turns; an eight-step
return after the interior six turns LRRRRL inspects just the final turn.
No orientation, reference board or initial head location is assumed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

/-- The initial direction is the first displacement, not the incoming
heading. The list describes turns after that displacement. -/
def finish (q : Point) (d : Direction) : List Bool → Point
  | [] => move q d
  | c::cs => finish (move q d) (turn c d) cs

theorem finish_run (s : State) (t : Nat) (cs : List Bool)
    (he : ∀ i, i<cs.length → cs[i]? = some (readColor s (t+1+i))) :
    (run s (t+1+cs.length)).pos = finish (run s t).pos (run s (t+1)).dir cs := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    have hc : c = readColor s (t+1) := Option.some.inj (he 0 (by simp))
    rw [List.length_cons,show t+1+(cs.length+1)=t+1+1+cs.length by omega,ih (t+1) (by
      intro i hi
      rw [Nat.add_assoc (t+1) 1 i,Nat.add_comm 1 i]
      exact he (i+1) (by simp [hi]))]
    rw [finish,hc]
    rfl

theorem four (s : State) (t : Nat) :
    Hit s t 4 ↔ readColor s (t+1)=readColor s (t+2) ∧
      readColor s (t+2)=readColor s (t+3) := by
  have hp := finish_run s t [readColor s (t+1),readColor s (t+2),readColor s (t+3)]
    (by intro i hi; simp only [List.length_cons,List.length_nil] at hi
        have h : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases h with rfl|rfl|rfl <;> rfl)
  unfold Hit Delta.Same
  change (run s (t+1+3)).pos=_ ↔ _
  erw [hp]
  cases (run s (t+1)).dir <;> cases readColor s (t+1) <;>
    cases readColor s (t+2) <;> cases readColor s (t+3) <;>
    simp [finish,turn,Direction.left,Direction.right,move,Prod.ext_iff] <;> omega

theorem eight (s : State) (t : Nat)
    (h₁ : readColor s (t+1)=true) (h₂ : readColor s (t+2)=false)
    (h₃ : readColor s (t+3)=false) (h₄ : readColor s (t+4)=false)
    (h₅ : readColor s (t+5)=false) (h₆ : readColor s (t+6)=true) :
    Hit s t 8 ↔ readColor s (t+7)=true := by
  have hp := finish_run s t [true,false,false,false,false,true,readColor s (t+7)]
    (by intro i hi; simp only [List.length_cons,List.length_nil] at hi
        have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact congrArg some h₁.symm
        · exact congrArg some h₂.symm
        · exact congrArg some h₃.symm
        · exact congrArg some h₄.symm
        · exact congrArg some h₅.symm
        · exact congrArg some h₆.symm
        · rfl)
  unfold Hit Delta.Same
  change (run s (t+1+7)).pos=_ ↔ _
  erw [hp]
  cases (run s (t+1)).dir <;> cases readColor s (t+7) <;>
    simp [finish,turn,Direction.left,Direction.right,move,Prod.ext_iff] <;> omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
