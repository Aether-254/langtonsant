import SignRigidHook

/-!
# A local extension rule

The two observers know a common raw prefix, not just equal coincidence
tests. In a square they can infer the departing turn from the preceding
turn. If a square starts one step later, they infer it instead from
whether the earlier square closed. A seven-turn marker handles the remaining case.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

/-- The next unknown turn is f 7; f 1 through f 6 are known.
The tests defining the rule are imposed on the guide alone. -/
def Rule (f : Nat → Bool) : Prop :=
  (f 6=f 7 ∧ f 7=f 8) ∨ (f 7=f 8 ∧ f 8=f 9) ∨
  Hook f

def Probes (s z : State) (t : Nat) :=
  ∀ a, Hit s (t+a) 4 ↔ Hit z a 4

def Seeded (s z : State) (t n : Nat) :=
  ∀ i, i<n → readColor s (t+i)=readColor z i

variable {s z : State} {t a n : Nat}

theorem equiv (a b c : Bool) (h : a=b ↔ a=c) : b=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem infer {f g : Nat → Bool}
    (hs : ∀ i, i<7 → f i=g i) (hr : Rule g)
    (h₁ : (f 6=f 7 ∧ f 7=f 8) ↔ (g 6=g 7 ∧ g 7=g 8))
    (h₂ : (f 7=f 8 ∧ f 8=f 9) ↔ (g 7=g 8 ∧ g 8=g 9))
    (h₃ : Hook g
      → (f 7=true ↔ g 7=true)) : f 7=g 7 := by
  rcases hr with h|h|h
  · exact (h₁.mpr h).1.symm.trans ((hs 6 (by omega)).trans h.1)
  · have hh := h₂.mpr h
    rw [hs 6 (by omega),and_iff_left hh.1,and_iff_left h.1] at h₁
    exact equiv _ _ _ h₁
  · exact equiv true _ _ ((eq_comm).trans ((h₃ h).trans eq_comm))

theorem rule_step (h : Probes s z t) (hs : Seeded s z t (a+7))
    (hr : Rule (fun i => readColor z (a+i))) :
    readColor s (t+(a+7))=readColor z (a+7) := by
  have he (i : Nat) (hi : i<7) :
      readColor s (t+a+i)=readColor z (a+i) := by
    rw [Nat.add_assoc]
    exact hs _ (by omega)
  rw [←Nat.add_assoc]
  apply infer (f:=fun i => readColor s (t+a+i)) he hr
  · have hp := (h (a+5))
    rw [←Nat.add_assoc,four,four] at hp
    exact hp
  · have hp := (h (a+6))
    rw [←Nat.add_assoc,four,four] at hp
    exact hp
  · intro hm
    have hv : Hook (fun i => readColor s (t+a+i)) := by
      unfold Hook at hm ⊢
      simp only [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),
        he 4 (by omega),he 5 (by omega),he 6 (by omega)]
      exact hm
    rw [←hook hv,←hook hm,Nat.add_assoc t a 5]
    exact h (a+5)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
