import RecordPersist

/-!
# Every dense interval contains an entire translating witness

The historical enclosure at its start already contains all current
ink. Thus an interval of excessive record density certifies a witness
*inside* that interval, including a period bounded by its length.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {T N D : Nat} {a b c d : Int}

theorem local_width (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b)
    (hn : ¬Witnessed (run s T) N) :
    recordCharge N*(width s a b (T+N)-width s a b T)≤N := by
  obtain ⟨i,hi,j,hj,he⟩ := width_window s a b T N
  have hw := interval_records (head s a b T) (support h T) hn hi hj
  rw [he,Nat.add_sub_cancel_left,run_add,run_add]
  exact hw

theorem local_event_bound (h : InkRectangle s a b c d)
    (hn : ¬Witnessed (run s T) N) :
    recordCharge N*(events s a b c d T N).length≤2*N := by
  have hx := local_width (fun p hp => (h p hp).1) hn
  have hy : recordCharge N*(heightSpan s c d (T+N)-heightSpan s c d T)≤N := by
    apply local_width (s:=rotateState .east s) (fun p hp => ?_) (fun hw => hn ?_)
    · exact (h (rotatePoint (inverseRotation .east) p) hp).2
    rw [rotate_run] at hw
    exact hw.pullback
  have he := event_change s a b c d T N
  unfold extent at he
  have hc : (events s a b c d T N).length ≤ width s a b (T+N)-width s a b T+
      (heightSpan s c d (T+N)-heightSpan s c d T) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_add];omega

theorem local_event_scale (h : InkRectangle s a b c d)
    (hn : ¬Witnessed (run s T) N) (hD : 2*D≤recordCharge N) :
    D*(events s a b c d T N).length≤N := by
  have he := Nat.le_trans (Nat.mul_le_mul_right _ hD) (local_event_bound h hn)
  rw [Nat.mul_assoc] at he
  omega

theorem dense_inside (h : InkRectangle s a b c d) (hD : 2*D≤recordCharge N)
    (hd : N<D*(events s a b c d T N).length) : Witnessed (run s T) N :=
  Classical.byContradiction (fun hn => Nat.not_le.mpr hd (local_event_scale h hn hD))

theorem period_inside (h : Witnessed (run s T) N) :
    ∃ u P, ∃ v : Point, T≤u ∧ 0<P ∧ u+P≤T+N ∧ HighwayFrom s u P v ∧
      ∀ j, readColor s (u+j+P)=readColor s (u+j) := by
  obtain ⟨u,P,v,hp,ht,_,hh,hc⟩ := h
  refine ⟨T+u,P,v,by omega,hp,by omega,?_,?_⟩
  · intro n hn
    have hx := hh (n-T) (by omega)
    rw [←run_add,←run_add,show T+(n-T+P)=n+P by omega,show T+(n-T)=n by omega] at hx
    exact hx
  · intro j
    unfold readColor at *
    rw [Nat.add_assoc T u j,Nat.add_assoc,run_add s T,run_add s T]
    exact hc j

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.local_event_bound
#print axioms LangtonsAnt.FinitePassage.Span.local_event_scale
#print axioms LangtonsAnt.FinitePassage.Span.dense_inside
#print axioms LangtonsAnt.FinitePassage.Span.period_inside
