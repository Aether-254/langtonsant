import TraceCommon

/-!
# Explicit periodic limit points that cannot be realized forever
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

/-- Keep only departures of the same relative parity as r. -/
def slice (w : Nat → Bool) (r i : Nat) : Bool := w i && decide (i%2=r%2)

variable {s : State} {p z : Box} {v : Point} {w : Nat → Bool} {T P q : Nat}

theorem even (hh : HighwayFrom s T P v) : P%2=0 := by
  have hp : arrivalX s (T+P)=arrivalX s T := by
    unfold arrivalX
    rw [show T+P+1=T+1+P by omega,(hh _ (show T≤T+1 by omega)).2]
  rw [arrival_shift] at hp
  by_cases he : P%2=0
  · exact he
  rw [ite_eq_right he] at hp
  cases arrivalX s T <;> simp_all

theorem Cycle.slice_period (hw : Cycle w q) (he : q%2=0) (r : Nat) :
    Cycle (slice w r) q := by
  intro i
  simp only [slice,hw i,show (i+q)%2=i%2 by omega]

theorem Mixed.slice_nonempty (h : Mixed w) (r : Nat) : Nonempty (slice w r) := by
  obtain ⟨i,hi,hr⟩ := h r
  exact ⟨i,by simp [slice,hi,hr]⟩

theorem slice_single (w : Nat → Bool) (r : Nat) : ¬Mixed (slice w r) := by
  intro h
  obtain ⟨i,hi,hr⟩ := h (r+1)
  simp only [slice,Bool.and_eq_true,decide_eq_true_eq] at hi
  omega

theorem Suffix.slice_project (h : Suffix s z T w) (r : Nat) :
    Projection s z T (slice w r) := by
  intro i
  constructor
  · intro hi
    have hg := hi
    simp only [slice,Bool.and_eq_true] at hg
    exact ⟨(h i).trans hg.1,i,hi,rfl⟩
  rintro ⟨hb,j,hj,hp⟩
  simp only [slice,Bool.and_eq_true,decide_eq_true_eq] at hj ⊢
  exact ⟨(h i).symm.trans hb,hp.symm.trans hj.2⟩

theorem hidden (hh : HighwayFrom s T P v) (hx : v.1≠0) (hy : v.2≠0) (z : Box) :
    ∃ U, ∀ t≥U, ∀ r : Nat,
      let w := slice (fun i => bit s z (t+i)) r
      Cycle w P ∧ Nonempty w ∧ ¬Mixed w ∧ Limit s w ∧ ¬Common s w := by
  obtain ⟨U,_,he,_⟩ := event_schedule hh z.a z.b z.c z.d
  refine ⟨U,fun t ht r => ?_⟩
  let f := fun i => bit s z (t+i)
  have hf : Suffix s z t f := fun _ => rfl
  have hw : Cycle f P := by
    intro i
    dsimp only [f]
    rw [←Nat.add_assoc]
    exact he _ (by omega)
  refine ⟨hw.slice_period (even hh) r,(hf.both hh hx hy).slice_nonempty r,slice_single _ _,
    (hf.slice_project r).limit,?_⟩
  rintro ⟨p,A,h⟩
  exact slice_single f r (h.both hh hx hy)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.even
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cycle.slice_period
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Mixed.slice_nonempty
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.slice_single
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Suffix.slice_project
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.hidden
