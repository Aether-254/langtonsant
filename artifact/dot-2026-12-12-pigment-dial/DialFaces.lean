import DialField
import SealReach

/-!
# A finite library generated from one certified state

The reference starts six blocks west and north of the normalized
anchor. No simulation outcome is assumed. The already checked live
stencil and block displacement give its alignment and exact reads.
-/
namespace LangtonsAnt.Pigment.Dial
open Fourteen Seal BoardTrace
set_option maxHeartbeats 0
variable {p : Point} {i : Fin 104}

def origin : FiniteState := ⟨crown,(0,0),.east⟩

def model : FiniteState := origin.translate (-12,12)

def root : State := run model.toState (104*6)

def face (i : Fin 104) : State := run root i.val

def stencil (i : Fin 104) : List Point :=
  (model.run (104*6+i.val)).black.filter (fun p => decide (Active i p))

theorem paint0 : SeedMatch 0 (-2) origin.toState.board := by
  have g : Field origin.toState.board 0 0 crown := by
    intro a b _ _
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  exact (paint_iff g).mp (Bool.and_eq_true_iff.mp crown_chart.pass).2

theorem model_track : Track model.toState := by
  rw [model,FiniteState.toState_translate]
  exact (track_of_seed (s:=origin.toState) rfl paint0).translate _

theorem model_fresh (i : Fin 104) : Fresh i model.toState := by
  rw [model,FiniteState.toState_translate]
  refine ⟨by decide,by decide,?_⟩
  intro p h
  let q := subPoint p (-12,12)
  change origin.toState.board q=false
  cases e : origin.toState.board q with
  | false => rfl
  | true =>
    have m : q∈crown := of_decide_eq_true e
    obtain ⟨l,u⟩ := crown_chart.band q m
    have r := reach (X:=0) (Y:=0) paint0 (p:=q) (by omega) (by omega) e
    simp only [q,subPoint] at r
    rcases h with a|a
    · have x := stripe_x a;omega
    have y := stripe_y a;omega

theorem root_track : Track root := (model_track.blocks 6).1

theorem root_start : root.pos=(0,0) := by
  rw [root,(model_track.blocks 6).2]
  rfl

theorem face_pose (i : Fin 104) : (face i).pos=point i ∧ (face i).dir=dir i ∧
    middle (face i)=center i :=
  full root root_track root_start i

theorem face_eq (i : Fin 104) : face i=run model.toState (104*6+i.val) :=
  (run_add model.toState (104*6) i.val).symm

theorem mem_stencil :
    p∈stencil i ↔ (face i).board p=true ∧ Active i p := by
  rw [stencil,List.mem_filter,face_eq,←model.toState_run]
  simp only [FiniteState.toState,decide_eq_true_eq]

theorem stencil_list (i : Fin 104) :
    ∀ p, Active i p → ((face i).board p=true ↔ p∈stencil i) := by
  intro p g
  rw [mem_stencil]
  exact (and_iff_left g).symm

#print axioms paint0
#print axioms model_track
#print axioms model_fresh
#print axioms root_track
#print axioms root_start
#print axioms face_pose
#print axioms mem_stencil
end LangtonsAnt.Pigment.Dial
