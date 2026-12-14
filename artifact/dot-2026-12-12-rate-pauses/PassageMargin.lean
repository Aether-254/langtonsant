import PassageJoint

/-!
# A uniform charge for all four historical sides

Each axis has a 42-tick coefficient, with an additive correction that
improves as its pre-window enclosure grows. The two axes share elapsed
time, so summing and halving gives a coefficient of 21 per record.
-/
namespace LangtonsAnt.FinitePassage.Span

private theorem joint_estimate {r l A B N : Nat}
    (h : 4*(bill r+bill l)+2*(approach r A+approach l B)+
        2*min (r+approach r A) (l+approach l B) ≤ N+1+2*(r+l)) :
    42*(r+l)+2*min 147 (A+B) ≤ N+615 := by
  obtain ⟨h1,h2⟩ := bill_bound r
  obtain ⟨h3,h4⟩ := bill_bound l
  by_cases hr : r=0
  · omega
  by_cases hl : l=0
  · omega
  rw [approach,approach,ite_eq_right hr,ite_eq_right hl] at h
  omega

/-- Joint traffic in any initially occupied horizontal interval,
with no restriction on the vertical extent of the configuration. -/
theorem forty_two_interval {s : State} {a b : Int} {i j N : Nat}
    (h₀ : a≤s.pos.1 ∧ s.pos.1≤b)
    (hb : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b)
    (hi : i≤N) (hj : j≤N) :
    42*(((run s i).pos.1-b).toNat+(a-(run s j).pos.1).toNat)+
      2*min 147 (b-a).toNat ≤ N+615 := by
  have he : FreshSide s (b+1) := by
    refine ⟨by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h;have := hb p h;omega
  have hw : FreshSide (rotateState .south s) (-a+1) := by
    refine ⟨show -s.pos.1< -a+1 by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h
    have hh := hb (rotatePoint (inverseRotation .south) p) h
    change a≤ -p.1 ∧ -p.1≤b at hh
    omega
  have ht := joint_estimate (joint_clock he hw hi hj)
  rw [show (b-a).toNat=(b-s.pos.1).toNat+(s.pos.1-a).toNat by omega]
  exact ht

theorem forty_two_growth {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) (T N : Nat) :
    42*(width s a b (T+N)-width s a b T)+2*min 147 (width s a b T) ≤ N+615 := by
  obtain ⟨i,hi,j,hj,he⟩ := width_window s a b T N
  have hw := forty_two_interval (head s a b T) (support h T) hi hj
  rw [he,Nat.add_sub_cancel_left,run_add,run_add]
  exact hw

def margin (s : State) (a b c d : Int) (T : Nat) : Nat :=
  min 147 (width s a b T)+min 147 (heightSpan s c d T)

/-- Exact count convention: N departures starting at T, hence arrivals
T+1 through T+N. A record can enlarge any of the four historical sides. -/
theorem twenty_one_events {s : State} {a b c d : Int}
    (h : InkRectangle s a b c d) (T N : Nat) :
    21*(events s a b c d T N).length+margin s a b c d T ≤ N+615 := by
  have hx := forty_two_growth (s:=s) (a:=a) (b:=b) (fun p hp => (h p hp).1) T N
  have hy := forty_two_growth (s:=rotateState .east s) (a:=c) (b:=d)
    (fun p hp => (h (rotatePoint (inverseRotation .east) p) hp).2) T N
  have he := event_change s a b c d T N
  unfold extent heightSpan at he
  unfold margin heightSpan
  omega

theorem wide_events {s : State} {a b c d : Int} {T : Nat}
    (h : InkRectangle s a b c d)
    (hx : 147≤width s a b T) (hy : 147≤heightSpan s c d T) (N : Nat) :
    21*(events s a b c d T N).length ≤ N+321 := by
  have := twenty_one_events h T N
  unfold margin at this
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.forty_two_interval
#print axioms LangtonsAnt.FinitePassage.Span.forty_two_growth
#print axioms LangtonsAnt.FinitePassage.Span.twenty_one_events
#print axioms LangtonsAnt.FinitePassage.Span.wide_events
