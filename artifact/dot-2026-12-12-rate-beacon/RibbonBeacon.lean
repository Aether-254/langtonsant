import RibbonRawBare

/-!
# Absolute portal pose from a heading and two scalar observations.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

variable {s : State} {a b c d : Int} {t i j k : Nat} {u v : Int}

/-- Observe a heading and two signed scalar projections, not two poses. -/
structure Beacon where
  heading : Direction
  forward : Int
  transverse : Int

def observe (s : State) (t : Nat) : Beacon :=
  let q := (run s (t+1)).dir
  ⟨q,along q (run s (t+1)).pos,along q.left (run s (t+48)).pos⟩

def Beacon.origin (b : Beacon) : Point :=
  let x := b.forward+8
  let y := b.transverse+2
  match b.heading with
  | .east => (x,y)
  | .north => (-y,x)
  | .west => (-x,-y)
  | .south => (y,-x)

private structure Climb (s : State) (i j : Nat) (u : Int) : Prop where
  direction : (run s j).dir=(run s i).dir
  gain : along (run s i).dir (run s j).pos=along (run s i).dir (run s i).pos+u

private theorem Window.climb {z : Bool} (h : Window s i z) : Climb s i (i+104) 2 :=
  ⟨h.shift.1,h.shift.2⟩

private theorem Climb.add (h : Climb s i j u) (g : Climb s j k v) :
    Climb s i k (u+v) := by
  have hh := g.2
  rw [h.1,h.2] at hh
  exact ⟨g.1.trans h.1,by omega⟩

private theorem BasePanel.climbs (h : BasePanel s a b c d t)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Climb s (t+1) (t+417) 8 ∧ Climb s (t+48) (t+360) 6 := by
  have c0 : Climb s (t+1) (t+105) 2 := (h.window hs hw (k:=0) (by decide)).climb
  have c1 : Climb s (t+48) (t+152) 2 := (h.window hs hw (k:=1) (by decide)).climb
  have c2 : Climb s (t+105) (t+209) 2 := (h.window hs hw (k:=2) (by decide)).climb
  have c3 : Climb s (t+152) (t+256) 2 := (h.window hs hw (k:=3) (by decide)).climb
  have c4 : Climb s (t+209) (t+313) 2 := (h.window hs hw (k:=4) (by decide)).climb
  have c5 : Climb s (t+256) (t+360) 2 := (h.window hs hw (k:=5) (by decide)).climb
  have c6 : Climb s (t+313) (t+417) 2 := (h.window hs hw (k:=6) (by decide)).climb
  exact ⟨((c0.add c2).add c4).add c6,(c1.add c3).add c5⟩

theorem BasePanel.bearings (h : BasePanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    (run s (t+417)).dir=(run s (t+1)).dir ∧
    (run s (t+48)).dir=(run s (t+1)).dir.left ∧
    (run s (t+360)).dir=(run s (t+1)).dir.left := by
  obtain ⟨ha,hb⟩ := h.climbs hs hw
  have hp := (h.terminal proof hs hw).1
  have he : (chart s (t+360) false).next.positive=true := by
    rw [Chart.next_positive (perpendicular _ _ _),hp];rfl
  rw [Chart.positive,decide_eq_true_eq] at he
  simp only [chart,Chart.next,duration,Bool.false_eq_true,ite_false,
    show t+360+57=t+417 by omega] at he
  rw [ha.1] at he
  exact ⟨ha.1,hb.1.symm.trans he,he⟩

theorem EndPanel.coordinates (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let q := (run s (t+1)).dir
    along q (run s (t+417)).pos=along q (run s (t+1)).pos+8 ∧
    along q.left (run s (t+417)).pos=along q.left (run s (t+48)).pos+2 := by
  obtain ⟨ha,hb⟩ := h.base.climbs hs hw
  obtain ⟨hd,he,hf⟩ := h.base.bearings proof hs hw
  have hj := (tip h.base hs hw).side
  have hh := h.side proof hs hw
  have hr := hb.2
  dsimp only at hh
  rw [hd] at hh
  rw [he] at hr
  rw [hf,show t+360+57=t+417 by omega] at hj
  exact ⟨ha.2,by omega⟩

theorem EndPanel.pose (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    (run s (t+417)).pos=(observe s t).origin ∧
    (run s (t+417)).dir=(observe s t).heading := by
  refine ⟨?_,(h.base.bearings proof hs hw).1⟩
  have hh := h.coordinates proof hs hw
  dsimp only [observe,Beacon.origin] at hh ⊢
  cases hd : (run s (t+1)).dir <;> rw [hd] at hh <;>
    apply Prod.ext <;> simp only [along,Direction.left] at hh ⊢ <;> omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.bearings
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.coordinates
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.pose
