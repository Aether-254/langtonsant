import OddEdges

/-!
# A six-arrival partial corner with unrestricted northwest background.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

/-- The five intervals between six prescribed arrivals. Coordinates have not
been reflected; the right turn on a white eastern arrival is south. -/
structure Scene (q : Nat) (s : State) (X Y : Int) : Prop where
  east : s.dir=.east
  blank : ∀ p : Point, X≤p.1 ∨ p.2<Y → s.board p=false
  wall : ∀ k : Nat, k≤5 → ∀ i<q, (k=5 → i=0) →
    (run s (q*k+i)).pos.1≤X+↑(k/2) ∧ Y-↑((k+1)/2)≤(run s (q*k+i)).pos.2
  at_right : ∀ k : Nat, k≤2 → (run s (2*q*k)).pos.1=X+k
  at_bottom : ∀ k : Nat, k≤2 → (run s (2*q*k+q)).pos.2=Y-↑(k+1)

theorem realize {v : View} {t q : Nat} (hq : 0<q) (p : v.Gaps t q 5) (hl : v.Legit)
    (hw : v.Broad t q) (hd : v.facing t=.east) (he : v.facing (t+q)=.south) :
    Scene q (run v.s (t+1)) (v.hi t+1) (v.yaw.lo t) := by
  refine ⟨hd,View.blank_corner hl t,?_,?_,?_⟩
  · intro k hk i hi hi'
    have hh := p.corner_edges hq hw hd he k hk
    have hx := v.head_in (t+q*k+1+i)
    have hy := v.yaw.head_in (t+q*k+1+i)
    have hw' : v.hi (t+q*k+1+i)=v.hi (t+q*k+1) ∧
        v.yaw.lo (t+q*k+1+i)=v.yaw.lo (t+q*k+1) := by
      by_cases hl : k<5
      · exact p.between k i hl hi
      rw [hi' (by omega),Nat.add_zero];exact ⟨rfl,rfl⟩
    rw [←run_add,show t+1+(q*k+i)=t+q*k+1+i by omega,←View.yaw_x]
    change v.x _≤_ ∧ _≤v.yaw.x _
    omega
  · intro k hk
    have h₀ := p.corner_edges hq hw hd he (2*k) (by omega)
    have hf := p.directions hw hd he (2*k) (by omega)
    rw [ite_eq_left (by omega)] at hf
    have hx := (View.east_beat (p.1 _ (by omega)) hf).2.2
    rw [←run_add,show t+1+2*q*k=t+q*(2*k)+1 by
      rw [←Nat.mul_assoc q 2 k,Nat.mul_comm q 2];omega]
    change v.x _=_
    omega
  · intro k hk
    have h₀ := p.corner_edges hq hw hd he (2*k+1) (by omega)
    have hf := p.directions hw hd he (2*k+1) (by omega)
    rw [ite_eq_right (by omega)] at hf
    have hx := (View.south_beat (p.1 _ (by omega)) hf).2.2
    rw [←run_add,show t+1+(2*q*k+q)=t+q*(2*k+1)+1 by
      rw [Nat.mul_succ,←Nat.mul_assoc q 2 k,Nat.mul_comm q 2];omega,←View.yaw_x]
    omega


theorem Scene.lag {q : Nat} (ho : q%2=1) {s : State} {X Y : Int} (h : Scene q s X Y) :
    ∃ d : Nat, d≤q/2 ∧ d%2=q/2%2 ∧ s.pos=(X,Y+d) := by
  have hx : s.pos.1=X := by simpa using h.at_right 0 (by decide)
  have hy : Y≤s.pos.2 := by
    have ha := (h.wall 0 (by decide) 0 (by omega) (by simp)).2
    simpa using ha
  have hb : s.board s.pos=false := h.blank _ (.inl (by omega))
  have h1 : (run s 1).pos.2=s.pos.2-1 := by
    change (step s).pos.2=_
    simp [step,h.east,hb,turn,Direction.right,move]
  have h2 : (run s q).pos.2=Y-1 := by simpa using h.at_bottom 0 (by decide)
  have ht := paired_travel (rotateState .east s) 1 (q/2)
  dsimp only at ht
  rw [rotate_run,rotate_run] at ht
  simp only [rotateState,rotatePoint] at ht
  rw [show 1+2*(q/2)=q by omega] at ht
  exact ⟨(s.pos.2-Y).toNat,by omega,by omega,Prod.ext hx (by dsimp;omega)⟩

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.realize
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Scene.lag
