import RibbonWarm

/-!
# A first-block persistence test for historical records

After one complete translating block, records automatically persist.
Even in the first block, an advance in a direction d persists when
the total growth on that axis in that block does not exceed the
component of the drift along d. The old enclosure may be oversized.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

variable {s : State} {a b c d : Int} {T P t : Nat} {v : Point}

theorem edge_loop {x : Nat → Int} {m : Int}
    (h : ∀ i≥T, x (i+P)=x i+m) (hp : 0<P) (ht : T≤t)
    (hr : edge x b t<x (t+1))
    (hc : T+P≤t ∨ edge x b (T+P)≤edge x b T+m) :
    edge x b (t+P)<x (t+P+1) := by
  have hm : 0≤m := by
    rcases hc with hq|hq
    · have he := h (t+1-P) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at he
      have hw := Int.le_trans (edge_ge x b (t+1-P)) (edge_mono x b (show t+1-P≤t by omega))
      omega
    have hw := edge_mono x b (show T≤T+P by omega)
    omega
  obtain ⟨i,hi,he⟩ := edge_window x b t P
  rw [show t+P+1=t+1+P by omega,h _ (by omega)]
  by_cases hq : T+P≤t+i
  · have hx := h (t+i-P) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hx
    have hw := Int.le_trans (edge_ge x b (t+i-P)) (edge_mono x b (show t+i-P≤t by omega))
    omega
  have hw := Int.le_trans (edge_ge x b (t+i)) (edge_mono x b (show t+i≤T+P by omega))
  have hz := edge_mono x b ht
  omega

theorem east_loop (h : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t)
    (hr : eastEnd s b t<(run s (t+1)).pos.1)
    (hc : T+P≤t ∨ rise s a b T P≤2 ∧ along (run s (t+1)).dir v=2) :
    newColumn s a b (t+P)=true := by
  rw [newColumn,decide_eq_true_eq]
  right
  refine edge_loop (x:=fun i => (run s i).pos.1) (m:=v.1)
    (fun _ hi => congrArg Prod.fst (h _ hi).1) hp ht hr ?_
  apply hc.imp_right
  rintro ⟨hx,hy⟩
  rw [(Entry.advance_east hr).2] at hy
  change v.1=2 at hy
  have h₁ := head s a b T
  have h₂ := (edges_mono s a b (show T≤T+P by omega)).1
  change eastEnd s b (T+P)≤eastEnd s b T+v.1
  unfold rise width at hx
  omega

theorem column_loop (h : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t)
    (hr : newColumn s a b t=true)
    (hc : T+P≤t ∨ rise s a b T P≤2 ∧ along (run s (t+1)).dir v=2) :
    newColumn s a b (t+P)=true := by
  rw [newColumn,decide_eq_true_eq] at hr
  rcases hr with hl|he
  · rw [←Entry.turn_record]
    apply east_loop (h.rotate .south) hp ht
    · rw [(Entry.turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega
    apply hc.imp_right
    rintro ⟨hx,hy⟩
    constructor
    · unfold rise width at *
      rw [(Entry.turn_end s a b _).1,(Entry.turn_end s a b _).2,
        (Entry.turn_end s a b _).1,(Entry.turn_end s a b _).2]
      omega
    rw [rotate_run]
    exact (along_rotate .south _ _).trans hy
  exact east_loop h hp ht he hc

theorem record_loop (h : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t)
    (hr : record s a b c d t=true)
    (hc : T+P≤t ∨ rise s a b T P≤2 ∧ rise (rotateState .east s) c d T P≤2 ∧
      along (run s (t+1)).dir v=2) :
    record s a b c d (t+P)=true := by
  rw [record,Bool.or_eq_true] at hr ⊢
  refine hr.imp (fun hx => column_loop h hp ht hx (hc.imp_right (fun hh => ⟨hh.1,hh.2.2⟩)))
    (fun hy => column_loop (h.rotate .east) hp ht hy ?_)
  apply hc.imp_right
  intro hh
  rw [rotate_run]
  exact ⟨hh.2.1,(along_rotate .east _ _).trans hh.2.2⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.edge_loop
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.east_loop
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.column_loop
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.record_loop
