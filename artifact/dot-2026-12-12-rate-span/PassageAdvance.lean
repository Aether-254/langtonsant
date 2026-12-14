import PassageUniform

/-!
# Edge transport under an eventual translation

For a scalar trajectory with x(n+P)=x(n)+m, the running maximum
eventually advances by max(m,0) in every P-step window. This accounts
for the entire prehistory and any finite initial boundary. No recurrence
of the full board is needed.
-/
namespace LangtonsAnt.FinitePassage.Span

theorem edge_mono (x : Nat → Int) (b : Int) {t u : Nat} (h : t≤u) :
    edge x b t≤edge x b u := by
  induction h with
  | refl => exact Int.le_refl _
  | step h ih => rw [edge];omega

private theorem edge_overtake {x : Nat → Int} {T P : Nat} {m : Int}
    (h : ∀ n≥T, x (n+P)=x n+m) (hm : 0<m) (b : Int) :
    ∃ u≥T, edge x b T < edge x b u := by
  have hx (k : Nat) : x T+k ≤ x (T+k*P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega)]
      omega
  let k := (edge x b T-x T).toNat+1
  have he := Int.le_trans (hx k) (edge_ge x b (T+k*P))
  exact ⟨T+k*P,by omega,by dsimp [k] at *;omega⟩

private theorem edge_shift_at {x : Nat → Int} {T P t : Nat} {m : Int}
    (h : ∀ n≥T, x (n+P)=x n+m) (b : Int) (ht : T+P≤t)
    (ha : 0<m → edge x b T<edge x b t) :
    edge x b (t+P)=edge x b t + max m 0 := by
  obtain ⟨i,hi,he⟩ := edge_window x b (T+P) (t-T)
  rw [show T+P+(t-T)=t+P by omega,show T+P+i=T+i+P by omega,h _ (by omega)] at he
  have hb := edge_mono x b ht
  have hh := Int.le_trans (edge_ge x b (T+i)) (edge_mono x b (show T+i≤t by omega))
  have hn := edge_mono x b (show t≤t+P by omega)
  by_cases hm : 0<m
  · obtain ⟨j,hj,he'⟩ := edge_window x b T (t-T)
    rw [show T+(t-T)=t by omega] at he'
    have heq := ha hm
    have hf := Int.le_trans (edge_ge x b (T+j+P))
      (edge_mono x b (show T+j+P≤t+P by omega))
    rw [h _ (by omega)] at hf
    omega
  omega

theorem edge_transport {x : Nat → Int} {T P : Nat} {m : Int}
    (h : ∀ n≥T, x (n+P)=x n+m) (b : Int) :
    ∃ U≥T+P, ∀ t≥U, edge x b (t+P)=edge x b t + max m 0 := by
  by_cases hm : 0<m
  · obtain ⟨u,_,hu⟩ := edge_overtake h hm b
    refine ⟨max u (T+P),by omega,fun t ht => edge_shift_at h b (by omega) ?_⟩
    intro _
    exact Int.lt_of_lt_of_le hu (edge_mono x b (by omega))
  exact ⟨T+P,Nat.le_refl _,fun _ ht => edge_shift_at h b ht (fun h' => (hm h').elim)⟩

theorem width_transport {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (a b : Int) :
    ∃ U≥T+P, ∀ t≥U, width s a b (t+P)=width s a b t+v.1.natAbs := by
  have hx (n : Nat) (hn : T≤n) : (run s (n+P)).pos.1=(run s n).pos.1+v.1 :=
    congrArg Prod.fst (h n hn).1
  have hw (n : Nat) (hn : T≤n) : -(run s (n+P)).pos.1= -(run s n).pos.1+ -v.1 := by
    rw [hx n hn];omega
  obtain ⟨u,hu,he⟩ := edge_transport (x := fun n => (run s n).pos.1) hx b
  obtain ⟨w,_,hg⟩ := edge_transport (x := fun n => -(run s n).pos.1) hw (-a)
  refine ⟨max u w,by omega,?_⟩
  intro t ht
  have h₁ := he t (by omega)
  have h₂ := hg t (by omega)
  have hh := head s a b t
  unfold width eastEnd westEnd at *
  omega

theorem extent_transport {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (a b c d : Int) :
    ∃ U≥T+P, ∀ t≥U, extent s a b c d (t+P)=extent s a b c d t+
      (v.1.natAbs+v.2.natAbs) := by
  obtain ⟨u,hu,hx⟩ := width_transport h a b
  obtain ⟨w,_,hy⟩ := width_transport (h.rotate .east) c d
  refine ⟨max u w,by omega,?_⟩
  intro t ht
  unfold extent heightSpan
  rw [hx t (by omega),hy t (by omega)]
  change _ + (_+v.2.natAbs) = _
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.edge_transport
#print axioms LangtonsAnt.FinitePassage.Span.width_transport
#print axioms LangtonsAnt.FinitePassage.Span.extent_transport
