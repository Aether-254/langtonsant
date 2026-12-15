import DockPhase
import GraftDensity

/-!
# A reusable half-plane start

A template has its head at the origin entering east. Its entire
future stays in the closed east half-plane and all of its initial
ink is eventually queried. The highway may begin after a transient.
-/
namespace LangtonsAnt.Pigment.Dock
open Ledger Strata Dial Fuse
set_option maxHeartbeats 900000
variable {f : FiniteState} {s : State} {i : Fin 104}

structure Template (f : FiniteState) : Prop where
  origin : f.pos=(0,0)
  heading : f.dir=.east
  closed : ∀ k, 0≤(run f.toState k).pos.1
  unique : f.black.Nodup
  active : ∀ p∈f.black, ∃ k, (run f.toState k).pos=p
  standard : EventuallyStandard f.toState

theorem Template.ink (u : Template f) {p : Point} (h : p∈f.black) : 0≤p.1 := by
  obtain ⟨k,rfl⟩ := u.active p h
  exact u.closed k

theorem together (ps : List Point) (p : ∀ q∈ps, ∃ k, (run s k).pos=q) :
    ∃ N, ∀ q∈ps, ∃ k<N, (run s k).pos=q := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,e⟩ := p x (List.mem_cons_self ..)
    obtain ⟨n,a⟩ := ih (fun _ b => p _ (List.mem_cons_of_mem _ b))
    refine ⟨k+n+1,?_⟩
    intro y t
    rcases List.mem_cons.mp t with rfl|b
    · exact ⟨_,by omega,e⟩
    obtain ⟨j,v,w⟩ := a _ b
    exact ⟨j,by omega,w⟩

theorem Template.exposed (u : Template f) : ∃ N, Covered f N :=
  together _ u.active

theorem phased (h : Signal s i) : EventuallyStandard s := by
  apply standard_trace.mp
  refine ⟨206-i.val,?_⟩
  intro j
  rw [h,Seal.hue,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show (i.val+(206-i.val+j)+2)%104=j%104 by omega]

def centre (f : FiniteState) :=
  (f.rotate (eastify f.dir)).translate (negPoint (rotatePoint (eastify f.dir) f.pos))

theorem centre_state (f : FiniteState) : (centre f).toState=align f.toState := by
  rw [centre,FiniteState.toState_translate,FiniteState.toState_rotate]
  rfl

theorem centre_cost (f : FiniteState) : (centre f).black.length=f.black.length := by
  simp only [centre,FiniteState.translate,FiniteState.rotate,List.length_map]

theorem centre_template (h : Protected f.toState)
    (p : ∀ q∈f.black, ∃ k, (run f.toState k).pos=q) (u : f.black.Nodup)
    (z : EventuallyStandard f.toState) : Template (centre f) := by
  have a := aligned f.toState
  rw [←centre_state] at a
  refine ⟨a.1,a.2,?_,?_,?_,?_⟩
  · intro k
    rw [centre_state,aligned_x]
    exact Int.sub_nonneg.mpr (h k)
  · have q : (f.black.map (rotatePoint (eastify f.dir))).Nodup := by
      apply u.map
      intro x y e b
      exact e (by simpa using congrArg (rotatePoint (inverseRotation (eastify f.dir))) b)
    apply q.map
    intro x y e b
    let v := negPoint (rotatePoint (eastify f.dir) f.pos)
    exact e (by simpa [v] using congrArg (fun p => subPoint p v) b)
  · intro x e
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp e
    obtain ⟨q,w,rfl⟩ := List.mem_map.mp v
    obtain ⟨k,b⟩ := p _ w
    refine ⟨k,?_⟩
    rw [centre_state,align,translate_run,rotate_run]
    simp only [translate,rotateState,b]
    rfl
  · apply standard_trace.mp
    rw [centre_state,show readColor (align f.toState)=readColor f.toState
      from funext (aligned_color _)]
    exact standard_trace.mpr z

theorem bare_active (i : Fin 104) : ∀ p∈(bare i).black, ∃ k, (run (bare i).toState k).pos=p := by
  intro p e
  obtain ⟨k,t⟩ := zone_iff.mp ((mem_mask (i:=i)).mp e).1
  exact ⟨k,((base_reads i).pose k).1.trans (by rwa [face,←run_add] at t)⟩

theorem at_phase (h : Docked i) : Template (centre (bare i)) :=
  centre_template ((signal (bare_signal i)).mpr h) (bare_active i)
    (rewind_nodup _) (phased (bare_signal i))

#print axioms Template.ink
#print axioms Template.exposed
#print axioms phased
#print axioms centre_state
#print axioms centre_cost
#print axioms centre_template
#print axioms bare_active
#print axioms at_phase
end LangtonsAnt.Pigment.Dock
