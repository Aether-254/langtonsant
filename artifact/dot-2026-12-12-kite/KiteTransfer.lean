import KiteField

/-!
# The exact infinite trace transferred to the fresh facet
-/
namespace LangtonsAnt.Pigment.Kite
open Palette Dock
set_option maxHeartbeats 750000
variable {L t X j : Nat} {r : Direction} {Y : Int} {f g : FiniteState} {s : State}

theorem Entry.origin (a : Entry s L t r X Y) :
    (view X r Y (run s t)).pos=(0,0) ∧ (view X r Y (run s t)).dir=.east := by
  refine ⟨?_,a.heading⟩
  apply Prod.ext <;> simp only [view,translate,rotateState,a.edge,negPoint,addPoint] <;> omega

theorem Entry.trace (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) (k : Nat) :
    Fuse.Same (view X r Y (run (attach f starter X r Y).toState t)) starter.toState k := by
  obtain ⟨x,d⟩ := (a.copied a.kept).origin
  apply (Fuse.cylinder (s:=view X r Y (run (attach f starter X r Y).toState t))
    (t:=starter.toState) x d).mpr
  intro i _
  rw [view_board]
  exact a.start b (protected_run checked.1 checked.2.1 i)

theorem Entry.pose (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) (k : Nat) :
    (run (attach f starter X r Y).toState (t+k)).pos=send X r Y (run starter.toState k).pos ∧
    rotateDir r (run (attach f starter X r Y).toState (t+k)).dir=(run starter.toState k).dir := by
  obtain ⟨x,d⟩ := (a.copied a.kept).origin
  obtain ⟨p,e,_⟩ := Fuse.route x d (a.trace b k)
  rw [view,translate_run,rotate_run] at p e
  rw [run_add]
  exact ⟨by rw [←p];exact (view_pos X r Y _).symm,e⟩

theorem Entry.shield (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) (k : Nat) :
    (L:Int)<weight (rotatePoint r (run (attach f starter X r Y).toState (t+k)).pos) := by
  rw [(a.pose b k).1,forward]
  have c := protected_run checked.1 checked.2.1 k
  have u := a.level
  simp only [weight,addPoint,hub] at c ⊢
  omega

theorem Entry.colors (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) (k : Nat) :
    readColor (attach f starter X r Y).toState (t+k)=readColor starter.toState k := by
  have h := a.trace b (k+1) k (by omega)
  rw [view,translate_readColor,rotate_readColor] at h
  unfold readColor at h ⊢
  rwa [run_add]

theorem Entry.phase (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) :
    Fuse.Signal (run (attach f starter X r Y).toState (t+290)) 0 := by
  intro k
  have p := signal checked.2.1 k
  have c := a.colors b (290+k)
  unfold readColor at p c ⊢
  rw [←run_add] at p
  rw [←run_add,Nat.add_assoc]
  exact c.trans p

#print axioms Entry.origin
#print axioms Entry.trace
#print axioms Entry.pose
#print axioms Entry.shield
#print axioms Entry.colors
#print axioms Entry.phase
end LangtonsAnt.Pigment.Kite
