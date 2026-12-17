import CostLedger

/-!
# Uniform post-translation mass cap on every historical observer
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

open Cost

variable {s : State} {v : Point} {T P t : Nat}

/-- Every new candidate entering this window has a translated
predecessor in the recorded history through t. The i=0 endpoint
already contributes to the starting edge. -/
theorem edge_cap {x : Nat → Int} {m : Int}
    (h : ∀ j≥T, x (j+P)=x j+m) (ht : T+P≤t+1) (b : Int) :
    edge x b (t+P)≤edge x b t+max m 0 := by
  obtain ⟨i,hi,he⟩ := edge_window x b t P
  by_cases hz : i=0
  · subst i
    rw [Nat.add_zero] at he
    have := edge_ge x b t
    omega
  have hg := h (t+i-P) (by omega)
  rw [show t+i-P+P=t+i by omega] at hg
  have := Int.le_trans (edge_ge x b (t+i-P)) (edge_mono x b (show t+i-P≤t by omega))
  omega

theorem width_cap (hh : HighwayFrom s T P v) (ht : T+P≤t+1) (a b : Int) :
    width s a b (t+P)≤width s a b t+v.1.natAbs := by
  have hx (n : Nat) (hn : T≤n) : (run s (n+P)).pos.1=(run s n).pos.1+v.1 :=
    congrArg Prod.fst (hh n hn).1
  have hw (n : Nat) (hn : T≤n) : -(run s (n+P)).pos.1= -(run s n).pos.1+ -v.1 := by
    rw [hx n hn];omega
  have h₁ := edge_cap (x:=fun n => (run s n).pos.1) hx ht b
  have h₂ := edge_cap (x:=fun n => -(run s n).pos.1) hw ht (-a)
  unfold width westEnd eastEnd
  omega

theorem extent_cap (hh : HighwayFrom s T P v) (ht : T+P≤t+1) (a b c d : Int) :
    extent s a b c d (t+P)≤extent s a b c d t+mass v := by
  have hx := width_cap hh ht a b
  have hy : heightSpan s c d (t+P)≤heightSpan s c d t+v.2.natAbs :=
    width_cap (hh.rotate .east) ht c d
  unfold extent mass
  omega

theorem tally_cap (hh : HighwayFrom s T P v) (ht : T+P≤t+1) (p : Box) :
    tally s p t P≤mass v := by
  have h := extent_cap hh ht p.a p.b p.c p.d
  rw [event_change] at h
  exact Nat.le_of_add_le_add_left h

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.edge_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.width_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.extent_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.tally_cap
