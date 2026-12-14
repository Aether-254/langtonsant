import RecordEntropy

/-!
# A record after one complete translating block persists at its phase

The historical enclosure may be arbitrarily oversized, and may
still delay some records. A record which *has* occurred once the
first full block is complete, however, persists at every subsequent
copy. Full eventual equality of the record signal is not assumed.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {u t P Q : Nat} {v : Point} {a b c d : Int}

theorem edge_persist {x : Nat → Int} {m : Int}
    (h : ∀ i≥u, x (i+P)=x i+m) (hp : 0<P) (ht : u+P≤t)
    (hr : edge x b t < x (t+1)) :
    0<m ∧ edge x b (t+P) < x (t+P+1) := by
  have hprev : x (t+1)=x (t+1-P)+m := by
    have he := h (t+1-P) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at he
  have hh := Int.le_trans (edge_ge x b (t+1-P)) (edge_mono x b (show t+1-P≤t by omega))
  have hm : 0<m := by omega
  obtain ⟨i,hi,he⟩ := edge_window x b t P
  have hx := h (t+i-P) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hx
  have hw := Int.le_trans (edge_ge x b (t+i-P)) (edge_mono x b (show t+i-P≤t by omega))
  rw [show t+P+1=t+1+P by omega,h _ (by omega)]
  omega

theorem column_persist (h : HighwayFrom s u P v) (hp : 0<P) (ht : u+P≤t)
    (hr : newColumn s a b t=true) : newColumn s a b (t+P)=true := by
  have hx (i : Nat) (hi : u≤i) : (run s (i+P)).pos.1=(run s i).pos.1+v.1 :=
    congrArg Prod.fst (h i hi).1
  have hw (i : Nat) (hi : u≤i) : -(run s (i+P)).pos.1= -(run s i).pos.1+ -v.1 := by
    rw [hx _ hi];omega
  unfold newColumn eastEnd westEnd at *
  rw [decide_eq_true_eq] at hr ⊢
  rcases hr with hs|hs
  · left
    have hc := (edge_persist (x:=fun n => -(run s n).pos.1) (b:=-a) hw hp ht (by omega)).2
    omega
  · exact .inr (edge_persist (x:=fun n => (run s n).pos.1) hx hp ht hs).2

theorem record_persist (h : HighwayFrom s u P v) (hp : 0<P) (ht : u+P≤t)
    (hr : record s a b c d t=true) : record s a b c d (t+P)=true := by
  rw [record,Bool.or_eq_true] at hr ⊢
  exact hr.imp (column_persist h hp ht) (column_persist (h.rotate .east) hp ht)

theorem record_persist_multiple (h : HighwayFrom s u P v) (hp : 0<P) (ht : u+P≤t)
    (hr : record s a b c d t=true) (hq : P ∣ Q) : record s a b c d (t+Q)=true := by
  obtain ⟨j,rfl⟩ := hq
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact record_persist h hp (by omega) ih

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.edge_persist
#print axioms LangtonsAnt.FinitePassage.Span.column_persist
#print axioms LangtonsAnt.FinitePassage.Span.record_persist
#print axioms LangtonsAnt.FinitePassage.Span.record_persist_multiple
