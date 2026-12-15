import RibbonStride

/-!
# An individual periodic edge clock

A positive shift of the horizontal record bits fixes both the
number of events in each shifted block and a speed constraint
with no startup loss. A live axis eventually has enough width
to know which side was crossed during one period.
-/
namespace LangtonsAnt.FinitePassage.Span

def AxisClock (s : State) (a b : Int) (U q : Nat) : Prop :=
  ∀ t≥U, newColumn s a b (t+q)=newColumn s a b t

variable {s : State} {a b : Int} {U q t j : Nat}

theorem AxisClock.shift (h : AxisClock s a b U q) (ht : U≤t)
    (hj : t≤j) : rise s a b j q=rise s a b t q := by
  have hm := rise_shift h ht (j-t)
  have hh := rise_add s a b t q (j-t)
  rw [Nat.add_comm q (j-t),rise_add,Nat.add_sub_of_le hj,hm] at hh
  omega

theorem AxisClock.price (h : AxisClock s a b U q)
    (hl : ∀ p, s.board p=true → a≤p.1 ∧ p.1≤b)
    (ht : U≤t) : 42*rise s a b t q≤q := by
  have hh := forty_two_growth hl t (q*616)
  have he := rise_repeat h ht 616
  unfold rise at *
  omega

theorem AxisClock.event (h : AxisClock s a b U q)
    (ht : U≤t) (hr : 0<rise s a b t q) :
    ∃ j≥t, newColumn s a b j=true ∧ q<width s a b j := by
  let u := t+q*(q+1)
  have he := rise_repeat h ht (q+1)
  have ht' : t≤u := Nat.le_add_right _ _
  have hm := Nat.le_mul_of_pos_right (q+1) hr
  have hu : q<width s a b u := by
    rw [rise] at he
    unfold u
    omega
  have hx : 0<rise s a b u q := by rw [h.shift ht ht'];exact hr
  rw [column_count] at hx
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hx
  exact ⟨u+i,by omega,(List.mem_filter.mp hi).2,
    Nat.lt_of_lt_of_le hu (width_mono _ _ _ (by omega))⟩

def AtSide (s : State) (a b : Int) (t : Nat) : Prop :=
  (run s t).pos.1=westEnd s a t ∨ (run s t).pos.1=eastEnd s b t

theorem new_on_side (hc : newColumn s a b t=true) : AtSide s a b (t+1) := by
  rw [newColumn,decide_eq_true_eq] at hc
  unfold AtSide
  unfold westEnd eastEnd at hc ⊢
  rw [edge,edge]
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.AxisClock.shift
#print axioms LangtonsAnt.FinitePassage.Span.AxisClock.price
#print axioms LangtonsAnt.FinitePassage.Span.AxisClock.event
#print axioms LangtonsAnt.FinitePassage.Span.new_on_side
