import RibbonBeacon

/-!
# Bounded-turn forecasting of the absolute trajectory and read colors.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- Predicted pose after k updates of the phase-95 word. -/
def Beacon.replay (b : Beacon) : Nat → Point × Direction
  | 0 => (b.origin,b.heading)
  | k+1 =>
    let previous := b.replay k
    let d := turn (certifiedColor (95+k)) previous.2
    (move previous.1 d,d)

def Beacon.velocity (b : Beacon) := drift b.heading

/-- Drop whole periods by translation. At most 103 explicit turns. -/
def Beacon.forecast (b : Beacon) (n : Nat) : Point × Direction :=
  let z := b.replay (n%104)
  let k := ((n/104:Nat):Int)
  ((z.1.1+k*b.velocity.1,z.1.2+k*b.velocity.2),z.2)

variable {s : State} {a b c d : Int} {t : Nat}

theorem EndPanel.velocity (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let v := (observe s t).velocity
    DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  have hh := h.physical proof hs hw
  dsimp only at hh
  rw [(h.pose proof hs hw).2] at hh
  exact ⟨drift_ok _,hh⟩

theorem EndPanel.color (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (n : Nat) :
    readColor s (t+417+n)=certifiedColor (95+n) := by
  have hc := (h.portal proof hs hw).all_reads n
  rw [view,rotate_readColor,Entry.center,translate_readColor,
    standardColor_eq_certifiedColor,readColor,←run_add] at hc
  exact hc

theorem EndPanel.replay (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (n : Nat) :
    (observe s t).replay n=((run s (t+417+n)).pos,(run s (t+417+n)).dir) := by
  induction n with
  | zero =>
    have hh := h.pose proof hs hw
    rw [Beacon.replay,Nat.add_zero,hh.1,hh.2]
  | succ n ih =>
    rw [Beacon.replay,ih,←h.color proof hs hw,←Nat.add_assoc]
    rfl

private theorem iterate_pose {T : Nat} {v : Point} (h : HighwayFrom s T 104 v)
    (i k : Nat) :
    let x := run s (T+i)
    (run s (T+i+104*k)).pos=(x.pos.1+(k:Int)*v.1,x.pos.2+(k:Int)*v.2) ∧
      (run s (T+i+104*k)).dir=x.dir := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h (T+i+104*k) (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc,hh.1,hh.2,ih.1,ih.2]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    exact ⟨Prod.ext (by dsimp only;omega) (by dsimp only;omega),True.intro⟩

theorem EndPanel.forecast (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (n : Nat) :
    (observe s t).forecast n=((run s (t+417+n)).pos,(run s (t+417+n)).dir) := by
  have hh := iterate_pose (h.velocity proof hs hw).2.1 (n%104) (n/104)
  dsimp only at hh
  rw [Nat.add_assoc,Nat.mod_add_div] at hh
  simp only [Beacon.forecast,h.replay proof hs hw,hh.1,hh.2]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.velocity
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.color
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.replay
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.forecast
