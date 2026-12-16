import GaugeFrame

/-!
# The origin trace agrees with the complete one-point observation
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Span RootWord

variable {v : View} {s : State} {w : List Bool} {U : Nat}

theorem pose (ht : Timed v.s U w) (hd : (run v.s U).dir=.east) (n : Nat) :
    (run (zero v U).s n).pos=(follow w n).pos ∧
    (run (zero v U).s n).dir=(follow w n).dir := by
  induction n with
  | zero => exact ⟨(start v U).1,(start v U).2.trans hd⟩
  | succ n ih =>
    have hr := (keeps v U n).trans (ht n)
    let z := zero v U
    change move (run z.s n).pos (turn (readColor z.s n) (run z.s n).dir)=_ ∧
      turn (readColor z.s n) (run z.s n).dir=_
    unfold z
    rw [hr,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem frame (ht : Timed v.s U w) (hd : (run v.s U).dir=.east) (n : Nat) :
    let z := zero v U
    let a := follow w n
    z.lo n=a.lo.1 ∧ z.hi n=a.hi.1 ∧ z.yaw.lo n=a.lo.2 ∧ z.yaw.hi n=a.hi.2 := by
  let z := zero v U
  have hx (i : Nat) : z.x i=(follow w i).pos.1 := congrArg Prod.fst (pose ht hd i).1
  have hy (i : Nat) : z.yaw.x i=(follow w i).pos.2 := by
    rw [View.yaw_x]
    exact congrArg Prod.snd (pose ht hd i).1
  induction n with
  | zero =>
    have x0 : z.x 0=0 := hx 0
    have y0 : z.yaw.x 0=0 := hy 0
    change -max (-0) (-z.x 0)=0 ∧ max 0 (z.x 0)=0 ∧
      -max (-0) (-z.yaw.x 0)=0 ∧ max 0 (z.yaw.x 0)=0
    rw [x0,y0];decide
  | succ n ih =>
    obtain ⟨ha,hb,hc,hf⟩ := ih
    dsimp only
    rw [(z.edge_step n).1,(z.edge_step n).2,(z.yaw.edge_step n).1,(z.yaw.edge_step n).2,
      hx,hy,ha,hb,hc,hf]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem unboxed (ht : Timed v.s U w) (hd : (run v.s U).dir=.east) (n : Nat) :
    lamp (zero v U) n=sight w n := by
  have hx : (zero v U).x (n+1)=(follow w (n+1)).pos.1 :=
    congrArg Prod.fst (pose ht hd (n+1)).1
  have hy : (zero v U).yaw.x (n+1)=(follow w (n+1)).pos.2 := by
    rw [View.yaw_x]
    exact congrArg Prod.snd (pose ht hd (n+1)).1
  obtain ⟨ha,hb,hc,hf⟩ := frame ht hd n
  apply Bool.eq_iff_iff.mpr
  change (zero v U).front n ↔ _
  rw [View.front_iff,View.crosses,View.crosses,ha,hb,hc,hf,hx,hy,sight,
    Stencil.beyond,decide_eq_true_eq]
  simp only [follow,Stencil.advance,or_assoc]

theorem moves (ht : Timed s U w) (hw : Primitive w) :
    HighwayFrom s U w.length (vector (run s U) 0 w.length) := by
  have hr : LeastReadPeriod w.length (readColor (run s U)) := by
    have he : readColor (run s U)=atBit w := funext fun i => (read_at s U i).trans (ht i)
    rw [he];exact hw
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc,run_add s U,run_add s U]
  exact (physical_root hr).1 j (Nat.zero_le _)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.pose
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.frame
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.unboxed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.moves
