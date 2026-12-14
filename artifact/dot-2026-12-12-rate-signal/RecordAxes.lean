import RecordMass

/-!
# Recovering the axis labels from an untagged binary signal

The movement axis alternates. Consequently an even shift preserves
the two types of record, whereas an odd shift exchanges them. This
does not recover the sign or the height of an individual crossing.
-/
namespace LangtonsAnt.FinitePassage.Span

def arrivalX (s : State) (t : Nat) := (run s (t+1)).dir.horizontal

theorem arrival_shift (s : State) (t q : Nat) :
    arrivalX s (t+q) = if q%2=0 then arrivalX s t else !arrivalX s t := by
  have hf (u : State) : (step u).dir.horizontal= !u.dir.horizontal := by
    cases hd : u.dir <;> cases hb : u.board u.pos <;>
      simp [step,hd,hb,turn,Direction.left,Direction.right,Direction.horizontal]
  induction q with
  | zero => rfl
  | succ q ih =>
    have hn : arrivalX s (t+(q+1))= !arrivalX s (t+q) := by
      unfold arrivalX
      rw [←Nat.add_assoc t q 1,run_succ s (t+q+1),hf]
    rw [hn,ih]
    by_cases he : q%2=0
    · rw [ite_eq_left he,ite_eq_right (by omega)]
    rw [ite_eq_right he,ite_eq_left (by omega),Bool.not_not]

private theorem no_move (s : State) (a b : Int) (t : Nat)
    (h : (run s (t+1)).pos.1=(run s t).pos.1) :
    newColumn s a b t=false := by
  have := head s a b t
  unfold newColumn
  rw [decide_eq_false_iff_not]
  omega

theorem record_axes (s : State) (a b c d : Int) (t : Nat) :
    newColumn s a b t=(record s a b c d t && arrivalX s t) ∧
    newColumn (rotateState .east s) c d t=(record s a b c d t && !arrivalX s t) := by
  have hp : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  by_cases hd : arrivalX s t=true
  · have hy : newColumn (rotateState .east s) c d t=false := by
      apply no_move
      rw [rotate_run,rotate_run]
      change (run s (t+1)).pos.2=(run s t).pos.2
      rw [hp]
      unfold arrivalX at hd
      cases hh : (run s (t+1)).dir <;> simp [-run_succ,hh,Direction.horizontal,move] at hd ⊢
    simp [record,hy,hd]
  have hx : newColumn s a b t=false := by
    apply no_move
    rw [hp]
    unfold arrivalX at hd
    cases hh : (run s (t+1)).dir <;> simp [-run_succ,hh,Direction.horizontal,move] at hd ⊢
  simp [record,hx,Bool.eq_false_iff.mpr hd]

theorem SignalCycle.axes {s : State} {a b c d : Int} {U q T : Nat}
    (h : SignalCycle s a b c d U q) (ht : U≤T) :
    let x := newColumn s a b
    let y := newColumn (rotateState .east s) c d
    x (T+q)=(if q%2=0 then x T else y T) ∧
    y (T+q)=(if q%2=0 then y T else x T) := by
  dsimp only
  obtain ⟨h1,h2⟩ := record_axes s a b c d T
  obtain ⟨h3,h4⟩ := record_axes s a b c d (T+q)
  rw [h1,h2,h3,h4,h T ht,arrival_shift]
  split <;> simp

def rise (s : State) (a b : Int) (T N : Nat) : Nat := width s a b (T+N)-width s a b T

theorem rise_add (s : State) (a b : Int) (T M N : Nat) :
    rise s a b T (M+N)=rise s a b T M+rise s a b (T+M) N := by
  have he := width_mono s a b (show T≤T+M by omega)
  have hf := width_mono s a b (show T+M≤T+M+N by omega)
  unfold rise
  rw [←Nat.add_assoc]
  omega

theorem rise_shift {s u : State} {a b c d : Int} {U q T : Nat}
    (h : ∀ t≥U, newColumn s a b (t+q)=newColumn u c d t)
    (ht : U≤T) (N : Nat) : rise s a b (T+q) N=rise u c d T N := by
  induction N with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_add,rise_add,ih]
    have hx := width_step s a b (T+q+n)
    rw [Nat.add_right_comm T q n,h _ (by omega)] at hx
    have hy := width_step u c d (T+n)
    unfold rise
    rw [Nat.add_right_comm T q n]
    omega

theorem rise_repeat {s : State} {a b : Int} {U q T : Nat}
    (h : ∀ t≥U, newColumn s a b (t+q)=newColumn s a b t)
    (ht : U≤T) (k : Nat) :
    rise s a b T (q*k)=k*rise s a b T q := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (q*k),rise_add,rise_shift h ht,ih,Nat.succ_mul]
    omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.record_axes
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.axes
#print axioms LangtonsAnt.FinitePassage.Span.rise_shift
#print axioms LangtonsAnt.FinitePassage.Span.rise_repeat
