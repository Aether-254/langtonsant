import LocalityCode

/-!
# Recurring rejected tests and short cyclic target validation
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Wheel Wheel.Focus

/-- Every length-L block contains a whole rejected 101-test. -/
def Fault (w : Nat → Bool) (L : Nat) :=
  ∀ t, ∃ b≥t, b+101≤t+L ∧ check (wordAt w b)=false

/-- A recurrence modulus for the length-101 factors alone. -/
def Return101 (w : Nat → Bool) (L : Nat) :=
  ∀ b t, ∃ j≥t, j+101≤t+L ∧ wordAt w j=wordAt w b

variable {w : Nat → Bool} {q L : Nat}

theorem Fault.reject (h : Fault w L) (t : Nat) : ¬Allowed w t L := by
  intro he
  obtain ⟨b,hb,hg,hn⟩ := h t
  have hx := check_word.mpr (he.inside hb hg)
  rw [hx] at hn;contradiction

theorem fault_of_return (hr : Return101 w L) (hw : w∉atlas) : Fault w L := by
  have he : ∃ b, check (wordAt w b)=false := by
    apply Classical.byContradiction
    intro hn
    exact hw (all_checks.mp (fun b => by
      cases e : check (wordAt w b) with
      | false => exact (hn ⟨b,e⟩).elim
      | true => rfl))
  obtain ⟨b,hb⟩ := he
  intro t
  obtain ⟨j,hj,hx,hg⟩ := hr b t
  exact ⟨j,hj,hx,by rw [hg,hb]⟩

theorem periodic_word (hw : Cycle w q) (b k : Nat) :
    wordAt w (b+q*k)=wordAt w b := by
  apply List.map_congr_left
  intro i _
  rw [slide,slide,Nat.add_right_comm,hw.mul]

theorem return_cycle (hw : Cycle w q) (hq : 0<q) : Return101 w (q+100) := by
  intro b t
  have hm := Nat.mod_lt b hq
  have hd : wordAt w (b%q)=wordAt w b := by
    have he := periodic_word hw (b%q) (b/q)
    rwa [Nat.mod_add_div,eq_comm] at he
  by_cases hl : t≤b%q
  · exact ⟨b%q,hl,by omega,hd⟩
  let x := t-1-b%q
  have hx : x=t-1-b%q := rfl
  have he := Nat.mod_add_div x q
  have hg := Nat.mod_lt x hq
  refine ⟨b%q+q*(x/q+1),?_,?_,(periodic_word hw _ _).trans hd⟩ <;>
    rw [Nat.mul_succ] <;> omega

/-- Under a cycle promise of length q, q local tests suffice.
The union of the tested intervals consists of q+100 departures. -/
theorem cyclic_iff (hw : Cycle w q) (hq : 0<q) :
    runCheck w 0 (q-1)=true ↔ w∈atlas := by
  rw [run_iff,show q-1+101=q+100 by omega]
  refine ⟨fun h => ?_,fun h => of_mem h _ _⟩
  exact Classical.byContradiction (fun hn => (fault_of_return (return_cycle hw hq) hn).reject 0 h)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.Fault.reject
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.fault_of_return
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.periodic_word
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.return_cycle
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.cyclic_iff
