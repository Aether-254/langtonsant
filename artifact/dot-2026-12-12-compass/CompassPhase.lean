import CompassTrace

/-!
# Returns of small realizations

If the minimum realization fits a box of radius three, a return
to the initial head must occur within 76 steps. The proof uses a
list of twelve candidate return times. It needs neither a claim
that they are the first times nor a recurrence assumption.
-/
namespace LangtonsAnt.Pigment.Compass
open Dial Fuse Seal Meter SpanRay Pocket
set_option maxHeartbeats 0
variable {i : Fin 104} {s : State} {b : Board} {k : Nat}

def echo : Nat → Nat
  | 8 => 4
  | 9 => 8
  | 12 => 4
  | 16 => 64
  | 17 => 40
  | 18 => 8
  | 19 => 4
  | 23 => 4
  | 26 => 28
  | 27 => 56
  | 84 => 76
  | 85 => 28
  | _ => 0

def ReturnPlan : Prop := ∀ i : Fin 104, capacity i≤3 →
  0<echo i.val ∧ echo i.val≤76 ∧ (puppet (i.val+echo i.val)).1=point i

theorem placed_at (a : Signal (Dial.candidate i b) i) (k : Nat) :
    (run (Dial.candidate i b) k).pos=(puppet (i.val+k)).1 := by
  rw [((show Reads i b from a).pose k).1]
  exact (placed root_track root_start _).1

theorem undo {r : Direction} {v : Point}
    (e : (run (translate v (rotateState r s)) k).pos=(translate v (rotateState r s)).pos) :
    (run s k).pos=s.pos := by
  rw [translate_run,rotate_run] at e
  cases r <;> simp only [translate,rotateState,addPoint,rotatePoint,Prod.mk.injEq] at e <;>
    apply Prod.ext <;> omega

theorem comes_back (h : CapacityOK) (plan : ReturnPlan) (old : Bounded s 3) (a : Immediate s) :
    ∃ k, 0<k ∧ k≤76 ∧ (run s k).pos=s.pos := by
  obtain ⟨i,z⟩ := a
  obtain ⟨u,v,w⟩ := plan i ((Pocket.fits_iff h).mp (Pocket.necessary old z))
  obtain ⟨r,q,b,e⟩ := SpanRay.normalize s i
  have x := z.change r q
  rw [e] at x
  refine ⟨_,u,v,undo (r:=r) (v:=q) ?_⟩
  rw [e,placed_at x,w]
  rfl

#print axioms placed_at
#print axioms undo
#print axioms comes_back
end LangtonsAnt.Pigment.Compass
