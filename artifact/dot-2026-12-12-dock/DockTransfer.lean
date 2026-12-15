import DockAttach

/-!
# Exact reuse of the template after the cut

The post-cut colors agree forever, and the query positions and
directions are related by the same fixed rigid placement.
-/
namespace LangtonsAnt.Pigment.Dock
open Ledger Palette Graft Strata
set_option maxHeartbeats 900000
variable {f u : FiniteState} {K t : Nat} {r : Direction} {Y : Int} {s : State}

def view (K : Nat) (r : Direction) (Y : Int) (s : State) :=
  translate (negPoint (hub K Y)) (rotateState r s)

theorem view_pos (K : Nat) (r : Direction) (Y : Int) (s : State) :
    send K r Y (view K r Y s).pos=s.pos := by
  have e : addPoint (hub K Y) (negPoint (hub K Y))=(0,0) := by
    apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
  simp only [view,send,translate,rotateState,←addPoint_assoc,e,zero_addPoint,
    rotatePoint_inverse]

theorem view_board (K : Nat) (r : Direction) (Y : Int) (s : State) (p : Point) :
    (view K r Y s).board p=s.board (send K r Y p) := by
  have e : subPoint p (negPoint (hub K Y))=addPoint (hub K Y) p := by
    apply Prod.ext <;> simp only [subPoint,addPoint,negPoint] <;> omega
  simp only [view,send,translate,rotateState,e]

theorem entry (z : Exit s K t r Y) :
    (view K r Y (run s t)).pos=(0,0) ∧ (view K r Y (run s t)).dir=.east := by
  refine ⟨?_,z.heading⟩
  apply Prod.ext <;> simp only [view,translate,rotateState,z.edge,negPoint,hub,addPoint] <;> omega

theorem Template.compare (a : Template u) (old : radius f≤K)
    (z : Exit f.toState K t r Y) (k : Nat) :
    Fuse.Same (view K r Y (run (attach f u K r Y).toState t)) u.toState k := by
  obtain ⟨x,d⟩ := entry (z.copied (a.keep z))
  apply (Fuse.cylinder (x.trans a.origin.symm) (d.trans a.heading.symm)).mpr
  intro j _
  rw [view_board]
  exact a.start old z (a.closed j)

theorem Template.colors (a : Template u) (old : radius f≤K)
    (z : Exit f.toState K t r Y) (k : Nat) :
    readColor (attach f u K r Y).toState (t+k)=readColor u.toState k := by
  have h := a.compare old z (k+1) k (by omega)
  rw [view,translate_readColor,rotate_readColor] at h
  unfold readColor at h ⊢
  rwa [run_add]

theorem Template.pose (a : Template u) (old : radius f≤K)
    (z : Exit f.toState K t r Y) (k : Nat) :
    (run (attach f u K r Y).toState (t+k)).pos=send K r Y (run u.toState k).pos ∧
    rotateDir r (run (attach f u K r Y).toState (t+k)).dir=(run u.toState k).dir := by
  obtain ⟨x,d⟩ := entry (z.copied (a.keep z))
  obtain ⟨p,b,_⟩ := Fuse.route (x.trans a.origin.symm) (d.trans a.heading.symm)
    (a.compare old z k)
  rw [view,translate_run,rotate_run] at p b
  rw [run_add]
  exact ⟨by rw [←p];exact (view_pos K r Y _).symm,b⟩

theorem Template.protected (a : Template u) (old : radius f≤K)
    (z : Exit f.toState K t r Y) (k : Nat) :
    (K:Int)<(rotatePoint r (run (attach f u K r Y).toState (t+k)).pos).1 := by
  rw [(a.pose old z k).1,forward]
  have e := a.closed k
  simp only [addPoint,hub]
  omega

theorem Template.road (a : Template u) (old : radius f≤K)
    (z : Exit f.toState K t r Y) : EventuallyStandard (attach f u K r Y).toState := by
  obtain ⟨T,e⟩ := standard_trace.mpr a.standard
  apply standard_trace.mp
  exact ⟨t+T,fun j => by rw [Nat.add_assoc,a.colors old z,e]⟩

#print axioms view_pos
#print axioms view_board
#print axioms entry
#print axioms Template.compare
#print axioms Template.colors
#print axioms Template.pose
#print axioms Template.protected
#print axioms Template.road
end LangtonsAnt.Pigment.Dock
