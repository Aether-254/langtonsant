import BuoyChart
import TilesData

/-!
# Re-entry and coverage after an arbitrary quiet lead and script

Both hypotheses on the patch refer to the original unmodified
board. Past disjointness allows us to move the perturbation through
the whole prefix, then use the checked two-tile interfaces.
-/
namespace LangtonsAnt.Pigment.Buoy
open Tiles
set_option maxHeartbeats 770000
variable {f : FiniteState} {r : Direction} {o p : Point} {k T : Nat} {xs : List Bool}

structure Free (f : FiniteState) (T : Nat) (r : Direction) (o : Point)
    (k : Nat) (xs : List Bool) : Prop where
  new : ∀ p∈patch r o k xs, p∉f.black
  past : ∀ i<T, (run f.toState i).pos∉patch r o k xs

theorem Free.start (a : Free f T r o k xs) :
    (add f r o k xs).toState=perturb (ink r o k xs) f.toState := by
  have eq : (fun p => decide (p∈f.black++patch r o k xs)) =
      fun p => decide (p∈f.black) ^^ ink r o k xs p := by
    funext z
    by_cases m : z∈patch r o k xs
    · simp [ink,m,a.new z m]
    simp [ink,m]
  exact congrArg (fun b => (⟨b,f.pos,f.dir⟩ : State)) eq

theorem Free.ready (a : Free f T r o k xs) (e : EntryAt f.toState T r o) :
    Ready (script k xs) (normalize r o (run (add f r o k xs).toState T)) := by
  rw [a.start,run_perturb_avoids _ _ _ (fun i l => decide_eq_false (a.past i l)),transport]
  exact AgreesBelow.perturb e _

def duration (k : Nat) (xs : List Bool) :=
  104*(k+xs.length)+444*xs.count true

theorem elapsed (k : Nat) (xs : List Bool) :
    Tiles.price (script k xs)=duration k xs := by
  rw [Tiles.price,length,count,duration]

def dest (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :=
  place r o (land (k+xs.length) (xs.count true))

theorem Free.reentry (a : Free f T r o k xs) (e : EntryAt f.toState T r o) :
    EntryAt (add f r o k xs).toState (T+duration k xs) r (dest r o k xs) := by
  have m := (a.ready e).end_chart checked
  rw [elapsed,length,count] at m
  have t := AgreesBelow.normalize_translate m
  rw [normalize_run,←run_add,normalize_shift] at t
  exact t

theorem Free.visited (a : Free f T r o k xs) (e : EntryAt f.toState T r o)
    (m : p∈patch r o k xs) :
    ∃ j≥T, j+440≤T+duration k xs ∧ (run (add f r o k xs).toState j).pos=p := by
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,t,b⟩ := (a.ready e).visited checked h
  rw [elapsed] at t
  refine ⟨T+i,by omega,by omega,?_⟩
  have v := congrArg (fun x => x.pos) (pose_run r o
    (normalize r o (run (add f r o k xs).toState T)) i)
  rw [pose_normalize,←run_add] at v
  exact v.trans (congrArg (place r o) b)

#print axioms Free.start
#print axioms Free.ready
#print axioms Free.reentry
#print axioms Free.visited
end LangtonsAnt.Pigment.Buoy
