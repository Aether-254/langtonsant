import StaircaseSource

/-!
# All four quarter-turns of the extremal endpoint

The direction parameter is the image of north under rotation.
The construction rotates the board and motion together, not by
a reflection or an interchange of white and black.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

variable {d : Direction}

def offset (d : Direction) (r : Nat) :=
  rotatePoint d ((r:Int),-(r:Int))

def Endpoint (s : State) (d : Direction) (r : Nat) :=
  (run s (2*r)).pos=addPoint s.pos (offset d r)

def family (o : Point) (d : Direction) (r : Nat) :=
  rotateState d (source (rotatePoint (inverseRotation d) o) r)

theorem atEven_eq (o : Point) (r : Nat) :
    atEven o r=addPoint o ((r:Int),-(r:Int)) := by
  simp only [atEven,addPoint,Int.sub_eq_add_neg]

theorem normalize_endpoint :
    Endpoint s d r ↔ Finish (rotateState (inverseRotation d) s) r := by
  rw [Finish,rotate_run,atEven_eq]
  change _ ↔ rotatePoint (inverseRotation d) (run s (2*r)).pos=
    addPoint (rotatePoint (inverseRotation d) s.pos) ((r:Int),-(r:Int))
  constructor
  · intro h
    rw [h,rotatePoint_add,offset,rotatePoint_inverse]
  intro g
  have a := congrArg (rotatePoint d) g
  rw [inverse_rotatePoint,rotatePoint_add,inverse_rotatePoint] at a
  exact a

theorem Small.rotate (v : Small s r) (d : Direction) : Small (rotateState d s) r := by
  obtain ⟨ps,b,y⟩ := v
  refine ⟨ps.map (rotatePoint d),by simpa,?_⟩
  intro p h
  exact List.mem_map.mpr ⟨rotatePoint (inverseRotation d) p,y _ h,inverse_rotatePoint d p⟩

theorem active_side (d : Direction) (s : State) (n : Nat) :
    (active (rotateState d s) n).length≤(active s n).length := by
  have h := (simple (rotateState d s) n).1.length_le_of_subset (transported _ _ _)
  rwa [List.length_map] at h

theorem active_rotation (d : Direction) (s : State) (n : Nat) :
    (active (rotateState d s) n).length=(active s n).length := by
  have h := active_side (inverseRotation d) (rotateState d s) n
  rw [rotateState_inverse] at h
  exact Nat.le_antisymm (active_side _ _ _) h

theorem Endpoint.lower (h : Endpoint s d r) : r-1≤(active s (2*r)).length := by
  have a := (normalize_endpoint.mp h).lower
  rwa [active_rotation] at a

theorem endpoint_active (e : 0<r) :
    Endpoint s d r ∧ (active s (2*r)).length≤r-1 ↔
      Receipt (rotateState (inverseRotation d) s) r := by
  rw [receipt_iff e,active_rotation,normalize_endpoint]

theorem family_pose (p : Point) (d : Direction) (r : Nat) :
    (family p d r).pos=p ∧ (family p d r).dir=d := by
  simp only [family,rotateState,source,inverse_rotatePoint,rotateDir_north,true_and]

theorem family_exists (p : Point) (d : Direction) (r : Nat) :
    Endpoint (family p d r) d r ∧ Small (family p d r) r ∧
      (active (family p d r) (2*r)).length=r-1 := by
  rw [normalize_endpoint,family,rotateState_inverse,active_rotation]
  have w := source_receipt (rotatePoint (inverseRotation d) p) r
  exact ⟨w.finish,(source_small _ _).rotate _,w.budget⟩

theorem family_iff (e : 0<r) :
    Endpoint s d r ∧ Small s r ↔ s=family s.pos d r := by
  constructor
  · rintro ⟨h,g⟩
    have y := (normalize_endpoint.mp h).unique (g.rotate _) e
    have v := congrArg (rotateState d) y
    rw [inverse_rotateState] at v
    exact v
  intro h
  have f := family_exists s.pos d r
  exact h.symm ▸ (show Endpoint (family s.pos d r) d r ∧ Small (family s.pos d r) r from
    ⟨f.1,f.2.1⟩)

#print axioms atEven_eq
#print axioms normalize_endpoint
#print axioms Small.rotate
#print axioms active_side
#print axioms active_rotation
#print axioms Endpoint.lower
#print axioms endpoint_active
#print axioms family_pose
#print axioms family_exists
#print axioms family_iff
end LangtonsAnt.Foreland.Staircase
