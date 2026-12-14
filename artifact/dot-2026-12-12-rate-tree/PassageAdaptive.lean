import PassageOptimize

/-!
# Adaptive width, record and box thresholds
-/
namespace LangtonsAnt.FinitePassage

theorem adaptive_interval {s : State} {a b : Int} {N i j : Nat}
    (h₀ : a≤s.pos.1 ∧ s.pos.1≤b)
    (hb : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    ((run s i).pos.1-b).toNat+(a-(run s j).pos.1).toNat≤axisLimit N := by
  have he : FreshSide s (b+1) := by
    refine ⟨by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h;have := hb p h;omega
  have hw : FreshSide (rotateState .south s) (1-a) := by
    refine ⟨show -s.pos.1<1-a by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h
    have hh := hb (rotatePoint (inverseRotation .south) p) h
    change a≤ -p.1 ∧ -p.1≤b at hh
    omega
  have h := adaptive_opposite he hw hn hi hj
  unfold reach at h
  rw [rotate_run] at h
  change ((run s i).pos.1+1-(b+1)).toNat+
    (-(run s j).pos.1+1-(1-a)).toNat≤axisLimit N at h
  omega

theorem Span.adaptive_growth {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) {T N : Nat}
    (hn : ¬Witnessed s (T+N)) :
    width s a b (T+N)≤width s a b T+axisLimit N := by
  obtain ⟨i,hi,j,hj,he⟩ := width_window s a b T N
  have hw := adaptive_interval (head s a b T) (support h T) (fun ht => hn ht.later) hi hj
  rw [he,run_add,run_add]
  exact Nat.add_le_add_left hw _

theorem Span.adaptive_events {s : State} {a b c d : Int} {T N : Nat}
    (h : InkRectangle s a b c d) (hn : ¬Witnessed s (T+N)) :
    (events s a b c d T N).length≤2*axisLimit N := by
  have hx := adaptive_growth (a := a) (b := b) (fun p hp => (h p hp).1) hn
  have hy : heightSpan s c d (T+N) ≤ heightSpan s c d T+axisLimit N := by
    apply adaptive_growth (s := rotateState .east s) (fun p hp => ?_) (fun hw => hn hw.pullback)
    exact (h (rotatePoint (inverseRotation .east) p) hp).2
  have he := event_change s a b c d T N
  unfold extent at he
  omega

/-- Uniform simultaneous alternative for all observations up to the
horizon and all its subwindows, with no unspecified constants. -/
theorem adaptive_alternative {s : State} {R : Nat} (h : SeedBox s R) (M : Nat) :
    Witnessed s M ∨
      ((∀ i≤M, boxRadius (run s i).pos ≤ R+headLimit M) ∧
       ∀ T N : Nat, T+N≤M → (Span.events s (-R) R (-R) R T N).length≤2*axisLimit N) := by
  by_cases hn : Witnessed s M
  · exact Or.inl hn
  refine Or.inr ⟨fun _ hi => adaptive_box h hn hi,?_⟩
  intro T N ht
  apply Span.adaptive_events h.rectangle.ink
  rintro ⟨u,P,v,hp,hl,hnz,hh,hc⟩
  exact hn ⟨u,P,v,hp,by omega,hnz,hh,hc⟩

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.adaptive_interval
#print axioms LangtonsAnt.FinitePassage.Span.adaptive_growth
#print axioms LangtonsAnt.FinitePassage.Span.adaptive_events
#print axioms LangtonsAnt.FinitePassage.adaptive_alternative
