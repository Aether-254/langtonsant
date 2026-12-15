import PulseSketch

/-!
# Physical realization of the blank-corner sketch

The historical edges bound the initial ink and all prior flips.
The projected corner bounds are retained at every time, not just
the six distinguished arrivals.
-/
namespace LangtonsAnt.FinitePassage.Pulse
open Span

namespace View
variable {v : View} {t : Nat}

private theorem old_ink (hl : v.Legit) (t : Nat) {p : Point}
    (h : (run v.s (t+1)).board p=true) :
    v.lo t≤p.1 ∧ p.1≤v.hi t := by
  by_cases hp : p=(run v.s t).pos
  · rw [hp];exact v.head_in t
  change flip (run v.s t).board (run v.s t).pos p=true at h
  rw [flip,ite_eq_right hp] at h
  exact support (s:=v.s) (a:=v.a) (b:=v.b) (fun q hq => (hl q hq).1) t p h

theorem blank_corner (hl : v.Legit) (t : Nat) :
    ∀ p : Point, v.hi t+1≤p.1 ∨ p.2<v.yaw.lo t → (run v.s (t+1)).board p=false := by
  intro p hp
  apply Bool.eq_false_iff.mpr
  intro hb
  have h₁ := old_ink hl t hb
  have h₂ : (run v.yaw.s (t+1)).board (rotatePoint .east p)=true := by
    change (run (rotateState .east v.s) (t+1)).board _=_
    rw [rotate_run]
    change (run v.s (t+1)).board (rotatePoint (inverseRotation .east) (rotatePoint .east p))=true
    rwa [rotatePoint_inverse]
  have hw : v.yaw.lo t≤p.2 := (old_ink (v.yaw_legit hl) t h₂).1
  omega

theorem Train.indoor (p : v.Train t 5) (hw : v.wide t)
    (hd : v.facing t=.east) (he : v.facing (t+21)=.south) (i : Nat) (hi : i≤105) :
    v.x (t+1+i)≤v.hi t+1+↑(i/42) ∧ v.yaw.lo t-↑((i+21)/42)≤v.yaw.x (t+1+i) := by
  let k := i/21
  let j := i%21
  have hk : k≤5 := by unfold k;omega
  have hj : j≤20 := by unfold j;omega
  have ht : t+1+i=t+21*k+1+j := by unfold k j;omega
  have his := p.corner_edges hw hd he k hk
  have hx := v.head_in (t+1+i)
  have hy := v.yaw.head_in (t+1+i)
  have hw' : v.hi (t+1+i)=v.hi (t+21*k+1) ∧ v.yaw.lo (t+1+i)=v.yaw.lo (t+21*k+1) := by
    rw [ht]
    by_cases h : k<5
    · exact p.between k j h hj
    have : j=0 := by unfold j;unfold k at h;omega
    rw [this,Nat.add_zero];exact ⟨rfl,rfl⟩
  have h₁ : i/42=k/2 := by unfold k;omega
  have h₂ : (i+21)/42=(k+1)/2 := by unfold k;omega
  omega

theorem Train.sketch (p : v.Train t 5) (hl : v.Legit) (hw : v.wide t)
    (hd : v.facing t=.east) (he : v.facing (t+21)=.south) :
    Sketch (run v.s (t+1)) (v.hi t+1) (v.yaw.lo t) := by
  refine ⟨hd,blank_corner hl t,?_,?_,?_,?_⟩
  · intro i hi;rw [←run_add];exact (p.indoor hw hd he i hi).1
  · intro i hi;rw [←run_add,←yaw_x];exact (p.indoor hw hd he i hi).2
  · intro k hk
    have h₀ := p.corner_edges hw hd he (2*k) (by omega)
    have hf := p.directions hw hd he (2*k) (by omega)
    rw [ite_eq_left (by omega)] at hf
    have hx := (east_beat (p.1 _ (by omega)) hf).2.2
    rw [←run_add,show t+1+42*k=t+21*(2*k)+1 by omega]
    change v.x _=_
    omega
  · intro k hk
    have h₀ := p.corner_edges hw hd he (2*k+1) (by omega)
    have hf := p.directions hw hd he (2*k+1) (by omega)
    rw [ite_eq_right (by omega)] at hf
    have hx := (south_beat (p.1 _ (by omega)) hf).2.2
    rw [←run_add,show t+1+(42*k+21)=t+21*(2*k+1)+1 by omega,←yaw_x]
    omega

end View

theorem Sketch.lag {s : State} {X Y : Int} (h : Sketch s X Y) :
    ∃ d : Nat, d≤10 ∧ d%2=0 ∧ s.pos=(X,Y+d) := by
  have hx : s.pos.1=X := by simpa using h.at_right 0 (by decide)
  have hy : Y≤s.pos.2 := by have ha := h.bottom 0 (by decide);rw [run_zero] at ha;omega
  have hb : s.board s.pos=false := h.blank _ (.inl (by omega))
  have h1 : (run s 1).pos.2=s.pos.2-1 := by
    change (step s).pos.2=_
    simp [step,h.east,hb,turn,Direction.right,move]
  have h2 : (run s 21).pos.2=Y-1 := by simpa using h.at_bottom 0 (by decide)
  have ht := paired_travel (rotateState .east s) 1 10
  dsimp only at ht
  rw [rotate_run,rotate_run] at ht
  simp only [rotateState,rotatePoint] at ht
  rw [show 1+2*10=21 by decide] at ht
  exact ⟨(s.pos.2-Y).toNat,by omega,by omega,Prod.ext hx (by dsimp;omega)⟩

theorem noCorner_of_sketch (h : ∀ (s : State) (X Y : Int), Sketch s X Y → False) : NoCorner :=
  fun _ _ p hl hw hd he => h _ _ _ (p.sketch hl hw hd he)

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.View.blank_corner
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Train.sketch
#print axioms LangtonsAnt.FinitePassage.Pulse.Sketch.lag
#print axioms LangtonsAnt.FinitePassage.Pulse.noCorner_of_sketch
