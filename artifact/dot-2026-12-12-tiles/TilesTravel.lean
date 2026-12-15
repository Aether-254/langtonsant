import TilesReturn
import Symmetry

/-!
# A freely concatenable family of standard tails

A true tile costs one marker and 548 updates, a false tile none and
104 updates. Each marker is read by 440 updates before the end.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {xs : List Bool} {b : Bool} {s : State} {p : Point}

def price (xs : List Bool) := 104*xs.length+444*xs.count true

theorem price_cons : price (b::xs)=delay b + price xs := by
  cases b <;> simp [price,delay] <;> omega

theorem undo_jump (b : Bool) : addPoint (jump b) (undo b)=(0,0) := by
  cases b <;> decide

theorem Ready.finished (h : Ready [] s) : StandardHighwayFrom s 0 (-2,-2) := by
  have a : perturb (mask []) highwaySeed.toState=highwaySeed.toState := by
    simp [perturb,mask,cells]
  unfold Ready at h
  rw [a] at h
  exact highwaySeed_standard.of_agreesBelow h highwaySeed_certificate.all_bounded

theorem Ready.standard (h : Ready xs s) (d : Facts) :
    StandardHighwayFrom s (price xs) (-2,-2) := by
  induction xs generalizing s with
  | nil => exact h.finished
  | cons b xs ih =>
    have r := (ih (h.resume d)).translate (jump b)
    rw [translate_add,undo_jump,translate_zero] at r
    rw [price_cons]
    exact r.of_run

theorem Ready.visited (h : Ready xs s) (d : Facts) (m : p∈cells xs) :
    ∃ k, k+440≤price xs ∧ (run s k).pos=p := by
  induction xs generalizing s p with
  | nil => simp [cells] at m
  | cons b xs ih =>
    rw [price_cons]
    rcases member.mp m with ⟨rfl,rfl⟩|a
    · exact ⟨108,by simp [delay],h.contact d⟩
    obtain ⟨k,l,r⟩ := ih (h.resume d) a
    refine ⟨delay b+k,by omega,?_⟩
    rw [translate_run,←run_add] at r
    have e := congrArg (addPoint (jump b)) r
    change addPoint (jump b) (addPoint (undo b) _) = _ at e
    rwa [←addPoint_assoc,undo_jump,zero_addPoint,addPoint_subPoint] at e

#print axioms Ready.finished
#print axioms Ready.standard
#print axioms Ready.visited
end LangtonsAnt.Pigment.Tiles
