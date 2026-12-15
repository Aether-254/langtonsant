import TilesWitness

/-!
# Returning to one common highway chart

Duration and displacement depend only on script length and number of
markers. At the designated time not just the pose but the entire future
read half-plane agrees with a common translate of the certified seed.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {xs : List Bool} {b : Bool} {s : State}

def land (m c : Nat) : Point := (-2*(m:Int)-6*(c:Int),-2*(m:Int)-6*(c:Int))
def target (m c : Nat) : Point := (-62-2*(m:Int)-6*(c:Int),-36-2*(m:Int)-6*(c:Int))
def At (s : State) (v : Point) : Prop :=
  AgreesBelow (weight v) s (translate v highwaySeed.toState)

theorem land_cons :
    land (b::xs).length ((b::xs).count true)=addPoint (jump b) (land xs.length (xs.count true)) := by
  cases b <;> apply Prod.ext <;> simp [land,addPoint,jump] <;> omega

theorem plus {v : Point} (h : At s v) (w : Point) :
    At (translate w s) (addPoint w v) := by
  have e := AgreesBelow.translate h w
  rw [translate_add,Int.add_comm,←weight_addPoint] at e
  exact e

theorem Ready.end_chart (h : Ready xs s) (d : Facts) :
    At (run s (price xs)) (land xs.length (xs.count true)) := by
  induction xs generalizing s with
  | nil =>
    have e : perturb (mask []) highwaySeed.toState=highwaySeed.toState := by
      simp [perturb,mask,cells]
    unfold Ready at h
    rw [e] at h
    change At s (0,0)
    unfold At
    rw [translate_zero]
    exact h
  | cons b xs ih =>
    have r := plus (ih (h.resume d)) (jump b)
    rw [translate_run,translate_add,undo_jump,translate_zero,←run_add] at r
    rw [price_cons,land_cons]
    exact r

theorem finish (d : Facts) (xs : List Bool) :
    At (run (initial xs).toState (latency xs.length (xs.count true)))
      (target xs.length (xs.count true)) := by
  have r := plus ((ready xs).end_chart d) origin
  have u : addPoint origin bring=(0,0) := by decide
  rw [translate_run,translate_add,u,translate_zero,←run_add,elapsed] at r
  have v : target xs.length (xs.count true) =
      addPoint origin (land (pad xs).length ((pad xs).count true)) := by
    apply Prod.ext <;> simp [target,land,origin,pad,addPoint] <;> omega
  rw [v]; exact r

theorem At.always {v : Point} (h : At s v) (k : Nat) :
    AgreesBelow (weight v) (run s k) (run (translate v highwaySeed.toState) k) := by
  have c := highwaySeed_certificate.translate v
  rw [Int.zero_add] at c
  exact c.matches_forever h k

#print axioms Ready.end_chart
#print axioms finish
#print axioms At.always
end LangtonsAnt.Pigment.Tiles
