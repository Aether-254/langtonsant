import NoisyOnes

/-!
# Detecting translation by strict improvement against the all-ones target
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Cost

variable {s : State} {v : Point} {T P : Nat} {a : Weights}

/-- A stronger observation than either budget: there is no additive
constant and the initial thresholds z themselves work for all lengths. -/
def ExactOnes (s : State) (z : Box) (a : Weights) (q r : Nat) :=
  ∀ A, ∃ t≥A, ∀ k, price a s z z ones t (q*k)=k*r

def Improvement (a : Weights) (F : Nat → Nat → Prop) :=
  ∃ q, 0<q ∧ ∃ r, r<a.err*q ∧ F q r

theorem exact_ones (hh : HighwayFrom s T P v) (a : Weights) (z : Box) :
    ExactOnes s z a P (a.err*(P-mass v)) := by
  obtain ⟨U,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  intro A
  let t := U+A
  refine ⟨t,by dsimp [t];omega,fun k => ?_⟩
  have hm : tally s z t (P*k)=k*mass v := he t (by dsimp [t];omega) k
  have hc : errors s z ones t (P*k)+tally s z t (P*k)=P*k :=
    mismatch_ones _ _
  have hg : errors s z ones t (P*k)=k*(P-mass v) := by
    rw [Nat.mul_sub,Nat.mul_comm k P];omega
  rw [price,(gap_zero z z).mpr rfl,Nat.mul_zero,Nat.zero_add,hg,Nat.mul_left_comm]

theorem exact_gain (hh : PeriodicTail s) (ha : 0<a.err) (z : Box) :
    Improvement a (ExactOnes s z a) := by
  obtain ⟨T,P,v,hp,h⟩ := hh
  have hv : 0<mass v := by
    have hne := h.drift_ne_zero hp
    obtain ⟨x,y⟩ := v
    simp only [ne_eq,Prod.mk.injEq] at hne
    unfold mass;dsimp only;omega
  exact ⟨P,hp,a.err*(P-mass v),Nat.mul_lt_mul_of_pos_left (by omega) ha,exact_ones h a z⟩

theorem gain_outer {z : Box} (h : Improvement a (ExactOnes s z a)) :
    Improvement a (Outer s z a ones) := by
  obtain ⟨q,hq,r,hr,g⟩ := h
  refine ⟨q,hq,r,hr,fun A => ?_⟩
  obtain ⟨t,ht,e⟩ := g A
  exact ⟨t,ht,0,fun k => ⟨z,by unfold Covers;omega,Nat.le_of_eq (e k)⟩⟩

theorem gain_budget {z : Box} (h : Improvement a (Outer s z a ones)) :
    Improvement a (Budget s z a ones) := by
  obtain ⟨q,hq,r,hr,g⟩ := h
  exact ⟨q,hq,r,hr,g.relax⟩

theorem gain_physical (hs : FiniteSupport s.board) {z : Box}
    (h : Improvement a (Budget s z a ones)) : PeriodicTail s := by
  obtain ⟨q,hq,r,hr,g⟩ := h
  apply Classical.byContradiction
  intro hn
  have he := silent_lower hs hn hq (w:=ones) (fun _ => rfl) g
  rw [marks_ones] at he
  omega

theorem ones_criterion (hs : FiniteSupport s.board) (ha : 0<a.err) (z : Box) :
    (PeriodicTail s ↔ Improvement a (Budget s z a ones)) ∧
    (PeriodicTail s ↔ Improvement a (Outer s z a ones)) ∧
    (PeriodicTail s ↔ Improvement a (ExactOnes s z a)) :=
  ⟨⟨fun h => gain_budget (gain_outer (exact_gain h ha z)),gain_physical hs⟩,
    ⟨fun h => gain_outer (exact_gain h ha z),fun h => gain_physical hs (gain_budget h)⟩,
    ⟨fun h => exact_gain h ha z,fun h => gain_physical hs (gain_budget (gain_outer h))⟩⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.exact_ones
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.exact_gain
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.gain_outer
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.gain_budget
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.gain_physical
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.ones_criterion
