import DialFaces

/-!
# Reading the incoming midpoint from a phase chart

Each required abscissa is either floor(m/2) or ceil(m/2)
for the corresponding doubled midpoint coordinate m. Equal
signed stripe data at these coordinates force equal midpoints.
-/
namespace LangtonsAnt.Pigment.Dial
open Seal BoardTrace
set_option maxHeartbeats 0
variable {p : Point} {s : State} {i : Fin 104} {n : Nat} {b : Board}

def Seen (i : Fin 104) (b : Board) : Prop :=
  ∀ p, Active i p → (b p=true ↔ p∈stencil i)

theorem seen_iff : Seen i b ↔ ∀ p, Active i p → b p=(face i).board p := by
  constructor
  · exact fun h p a => Bool.eq_iff_iff.mpr ((h p a).trans (stencil_list i p a).symm)
  intro e p a
  rw [e _ a]
  exact stencil_list _ _ a

theorem reference_seen (i : Fin 104) :
    Seen i (run model.toState (104*6+i.val)).board := by
  rw [←face_eq]
  exact stencil_list i

theorem col (fresh : Fresh i s) (v : Seen i (run s n).board)
    (X : Int) (e : pair (center i).1 X) :
    level X (stencil i)=clip (middle (run s n)).1 X := by
  have a := fresh.west
  have x := stripe_x e
  apply sparse_level (s:=s) (by omega)
  · intro p h
    exact fresh.white _ (Or.inl (by rw [h];exact e))
  intro p h
  exact v _ (Or.inl (Or.inl (by rw [h];exact e)))

theorem row (fresh : Fresh i s) (v : Seen i (run s n).board)
    (Y : Int) (e : pair (-(center i).2) Y) :
    level Y ((stencil i).map (rotatePoint .west))=clip (-(middle (run s n)).2) Y := by
  have a := fresh.north
  have y := stripe_y e
  have axis : (rotateState .west s).pos.1<Y := by
    change -s.pos.2<Y;omega
  have turn (u : State) : (middle (rotateState .west u)).1= -(middle u).2 := by
    cases d : u.dir <;> simp [middle,rotateState,rotateDir,rotatePoint,Direction.left,move,d] <;>
      omega
  rw [←turn,←rotate_run]
  apply sparse_level axis
  · intro p h
    apply fresh.white
    right
    change pair (-(center i).2) (-(-p.1))
    rw [Int.neg_neg,h];exact e
  intro p h
  rw [rotate_run]
  have f := v (rotatePoint .east p) (Or.inl (Or.inr (by
    change pair (-(center i).2) (-(-p.1))
    rw [Int.neg_neg,h];exact e)))
  change (run s n).board (rotatePoint .east p)=true ↔ _
  rw [f,List.mem_map]
  constructor
  · intro h
    exact ⟨rotatePoint .east p,h,inverse_rotatePoint .west p⟩
  rintro ⟨q,h,rfl⟩
  rwa [show rotatePoint .east (rotatePoint .west q)=q from rotatePoint_inverse .west q]

theorem read_axis {z m : Int} (a : ∀ X, pair m X → clip z X=clip m X) : z=m := by
  have l := a _ (Or.inl rfl)
  have u := a _ (Or.inr rfl)
  unfold clip remainder at l u
  omega

theorem locate (fresh : Fresh i s) (v : Seen i (run s n).board) :
    middle (run s n)=center i := by
  have wz : middle (run model.toState (104*6+i.val))=center i :=
    (congrArg middle (face_eq i).symm).trans (face_pose i).2.2
  apply Prod.ext
  · apply read_axis
    intro X e
    rw [←col fresh v X e,col (model_fresh i) (reference_seen i) X e,wz]
  have y : -(middle (run s n)).2= -(center i).2 := by
    apply read_axis
    intro Y e
    rw [←row fresh v Y e,row (model_fresh i) (reference_seen i) Y e,wz]
  omega

#print axioms seen_iff
#print axioms col
#print axioms row
#print axioms read_axis
#print axioms locate
end LangtonsAnt.Pigment.Dial
