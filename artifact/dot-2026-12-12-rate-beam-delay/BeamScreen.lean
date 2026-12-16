import BeamMass

/-!
# Masking one axis by enlarging only the initial historical enclosure
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

/-- Keep the same physical seed, but use the old vertical hull at R
as the new pair of *initial* vertical boundaries. -/
def screen (v : View) (R : Nat) : View :=
  ⟨v.s,v.a,v.b,v.yaw.lo R,v.yaw.hi R⟩

variable {v : View} {t R : Nat}

theorem screen_legit (h : v.Legit) (R : Nat) : (screen v R).Legit := by
  intro p hp
  have hv := (h p hp).2
  have he := edge_initial (fun n => (run v.yaw.s n).pos.1) v.d R
  have hw := edge_initial (fun n => -(run v.yaw.s n).pos.1) (-v.c) R
  refine ⟨(h p hp).1,?_⟩
  change -edge (fun n => -(run v.yaw.s n).pos.1) (-v.c) R≤p.2 ∧
      p.2≤edge (fun n => (run v.yaw.s n).pos.1) v.d R
  omega

theorem edge_screen (x : Nat → Int) (b : Int) (R n : Nat) :
    edge x (edge x b R) n=max (edge x b R) (edge x b n) := by
  induction n with
  | zero =>
    have := edge_initial x b R
    rw [edge,edge]
    omega
  | succ n ih => rw [edge,ih,edge];omega

theorem screen_early (v : View) (ht : t<R) :
    lamp (screen v R) t=newColumn v.s v.a v.b t := by
  have hw : newColumn v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t=false := by
    have he := Int.le_trans (edge_ge (fun n => (run v.yaw.s n).pos.1) v.d (t+1))
      (edge_mono _ _ (show t+1≤R by omega))
    have hw := Int.le_trans (edge_ge (fun n => -(run v.yaw.s n).pos.1) (-v.c) (t+1))
      (edge_mono _ _ (show t+1≤R by omega))
    change newColumn v.yaw.s (westEnd v.yaw.s v.c R) (eastEnd v.yaw.s v.d R) t=false
    unfold newColumn eastEnd westEnd
    rw [Int.neg_neg,edge_screen,edge_screen,decide_eq_false_iff_not]
    omega
  change (_ || newColumn v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t)=_
  rw [hw,Bool.or_false]
  rfl

theorem screen_late (v : View) (ht : R≤t) :
    lamp (screen v R) t=lamp v t := by
  have hw : newColumn v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t=
      newColumn v.yaw.s v.c v.d t := by
    have he := edge_mono (fun n => (run v.yaw.s n).pos.1) v.d ht
    have hw := edge_mono (fun n => -(run v.yaw.s n).pos.1) (-v.c) ht
    change newColumn v.yaw.s (westEnd v.yaw.s v.c R) (eastEnd v.yaw.s v.d R) t=_
    unfold newColumn eastEnd westEnd
    rw [Int.neg_neg,edge_screen,edge_screen,Int.max_eq_right hw,Int.max_eq_right he]
  change (_ || newColumn v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t)=_
  rw [hw]
  rfl


theorem screen_width (v : View) (ht : t≤R) :
    width v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t=v.yaw.spanX R := by
  have he := edge_mono (fun n => (run v.yaw.s n).pos.1) v.d ht
  have hw := edge_mono (fun n => -(run v.yaw.s n).pos.1) (-v.c) ht
  change width v.yaw.s (westEnd v.yaw.s v.c R) (eastEnd v.yaw.s v.d R) t=
      width v.yaw.s v.c v.d R
  unfold width eastEnd westEnd
  rw [Int.neg_neg,edge_screen,edge_screen,Int.max_eq_left hw,Int.max_eq_left he]

theorem screen_count (v : View) {P : Nat} (ht : t+P≤R) :
    count (screen v R) t P=rise v.s v.a v.b t P := by
  unfold count
  rw [record_rises]
  change _+rise v.yaw.s (v.yaw.lo R) (v.yaw.hi R) t P=_
  unfold rise
  rw [screen_width v ht,screen_width v (show t≤R by omega),Nat.sub_self,Nat.add_zero]
  rfl

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.screen_legit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.edge_screen
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.screen_early
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.screen_late
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.screen_width
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.screen_count
