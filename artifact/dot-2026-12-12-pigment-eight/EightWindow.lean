import EightEdge
import SealBorder
import FrameProbe

/-!
# The two remote coordinate gates

Each probe sees a displayed suffix of eligible stripes. Its exact
acceptance condition is a bound on one coordinate of the doubled
incoming midpoint. The arrival trial is run at that exact midpoint.
-/
namespace LangtonsAnt.Pigment.Eight
open Palette BoardTrace Seal
set_option maxHeartbeats 0
variable {s t : FiniteState} {ps : List Point} {n : Nat}

def gate (ps : List Point) : Int := Frame.peak ps - 8
def low (ps : List Point) : Int := Frame.depth ps - 8
def Clear (ps : List Point) : Prop :=
  ((extent ps/2:Nat):Int)≤gate ps ∧ ((extent ps/2:Nat):Int)≤low ps

instance (ps : List Point) : Decidable (Clear ps) := by unfold Clear;infer_instance

def look (ps : List Point) : Bool :=
  decide (Clear ps) &&
    match probe (gate ps).toNat ps,probe (low ps).toNat (ps.map (rotatePoint .west)) with
    | some x,some y => either (gate ps) ps (x,-y)
    | _,_ => false

def Found (t : State) (ps : List Point) : Prop :=
  Clear ps ∧ 2*(gate ps+1)≤(middle t).1 ∧ 2*(low ps+1)≤ -(middle t).2 ∧
    Arrives (gate ps) t 103

theorem front (d : Side 8 t.toState.board ps) : FrontList (gate ps) t.toState.board ps := by
  intro p e
  refine ⟨fun h => ?_,d.sub p⟩
  by_cases k : p∈ps
  · exact k
  have q := (d.hidden _ h k).1
  unfold gate at e
  omega

theorem subset (d : Side 8 t.toState.board ps) : ps⊆t.black := by
  intro p hp
  simpa [FiniteState.toState] using d.sub p hp

theorem east_probe (d : Side 8 t.toState.board ps) (rel : run s.toState n=t.toState)
    (old : (radius s:Int)≤gate ps) :
    probe (gate ps).toNat ps =
      if 2*(gate ps+1)≤(middle t.toState).1 then some (middle t.toState).1 else none := by
  have result := Frame.probe_partial (ps:=ps) (R:=(gate ps).toNat)
    rel (by omega) (subset d)
  rw [show ((gate ps).toNat:Int)=gate ps by omega] at result
  apply result
  intro p hp off
  have e := d.hidden p (by simp [FiniteState.toState,hp]) off
  unfold gate
  omega

theorem south_probe (d : Side 8 t.toState.board ps) (rel : run s.toState n=t.toState)
    (old : (radius s:Int)≤low ps) :
    probe (low ps).toNat (ps.map (rotatePoint .west)) =
      if 2*(low ps+1)≤ -(middle t.toState).2 then some (-(middle t.toState).2) else none := by
  rw [←midpoint_west]
  have result := Frame.probe_partial (ps:=ps.map (rotatePoint .west)) (R:=(low ps).toNat)
    (rotate_later rel .west) (by rw [radius_rotate];omega)
  rw [show ((low ps).toNat:Int)=low ps by omega] at result
  apply result
  · intro p hp
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨q,subset d m,rfl⟩
  intro p hp off
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp hp
  have e := (d.hidden q (by simp [FiniteState.toState,m])
    (fun k => off (List.mem_map.mpr ⟨q,k,rfl⟩))).2
  simp only [rotatePoint,low]
  omega

theorem look_iff (d : Side 8 t.toState.board ps) (rel : run s.toState n=t.toState)
    (small : 2*radius s≤extent ps) :
    look ps=true ↔ Found t.toState ps := by
  unfold look Found
  by_cases clear : Clear ps
  · have x : (radius s:Int)≤gate ps := by unfold Clear at clear;omega
    have y : (radius s:Int)≤low ps := by unfold Clear at clear;omega
    have a : s.toState.pos.1≤gate ps := by
      have h := norm_le (s:=s) (p:=s.pos) (by simp [points])
      change s.pos.1≤gate ps
      unfold norm at h;omega
    rw [east_probe d rel x,south_probe d rel y]
    by_cases e : 2*(gate ps+1)≤(middle t.toState).1
    · by_cases f : 2*(low ps+1)≤ -(middle t.toState).2
      · simp [clear,e,f,either_iff rel a e (front d)]
      simp [clear,e,f]
    simp [clear,e]
  simp [clear]

theorem look_sound (d : Side 8 t.toState.board ps) (rel : run s.toState n=t.toState)
    (small : 2*radius s≤extent ps) (yes : look ps=true) :
    EventuallyStandard s.toState := by
  have h := (look_iff d rel small).mp yes
  have e := h.2.2.2.standard
  rw [←rel] at e
  exact EventuallyStandard.of_run e

#print axioms east_probe
#print axioms south_probe
#print axioms look_iff
#print axioms look_sound
end LangtonsAnt.Pigment.Eight
