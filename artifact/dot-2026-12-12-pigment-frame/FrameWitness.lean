import FrameTile

/-!
# A translated fixed-size shape for every sufficiently late positive witness

One rotation works throughout the late tail. The location of the
275-site shape moves with the tail. The Patch requirement is part
of the witness: all black points outside the sample must be in the
common interior. Nothing in this statement bounds the waiting time.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette
set_option maxHeartbeats 0
variable {s : State} {r : Direction} {a b : Int} {n : Nat} {ps : List Point}

theorem patch_positive (rule : RouteRule) (seen : Patch (rotateState r (run s n)).board ps)
    (small : Fits s (extent ps)) (yes : sight ps=true) : EventuallyStandard s := by
  obtain ⟨f,rfl⟩ := finite_form (fits_finite small)
  rw [←f.toState_run,←FiniteState.toState_rotate] at seen
  have old : 2*radius (f.rotate r)≤extent ps := by
    rw [radius_rotate]
    exact fits_iff.mp small
  have h := sight_sound rule (patch_iff.mp seen)
    (rotate_later (f.toState_run n).symm r) old yes
  rw [FiniteState.toState_rotate] at h
  obtain ⟨T,v,hv,hh⟩ := h
  have back := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

def Witness (s : State) (n : Nat) (r : Direction) (a b : Int) : Prop :=
  let u := (rotateState r (run s n)).board
  let ps := sample a b u
  Patch u ps ∧ Fits s (extent ps) ∧ sight ps=true

theorem late_tiles (hs : FiniteSupport s.board) (h : EventuallyStandard s) :
    ∃ r : Direction, ∃ N, ∀ n≥N, ∃ a b, Witness s n r a b := by
  obtain ⟨f,rfl⟩ := finite_form hs
  obtain ⟨r,T,x,y,k⟩ := align h
  rw [←FiniteState.toState_rotate] at k
  obtain ⟨N,late⟩ := k.gallery
  refine ⟨r,N,?_⟩
  intro n hn
  have rel := rotate_later (f.toState_run n).symm r
  obtain ⟨C,a,b,g⟩ := late n hn _ rel
  have size := (g.size g.corner).1
  rw [radius_rotate] at size
  refine ⟨a,b,?_⟩
  unfold Witness
  rw [←f.toState_run,←FiniteState.toState_rotate]
  exact ⟨patch_iff.mpr g.corner,fits_iff.mpr size,g.sight g.corner rel⟩

theorem tile_witness (rule : RouteRule) (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n r a b, Witness s n r a b := by
  constructor
  · intro h
    obtain ⟨r,N,k⟩ := late_tiles hs h
    exact ⟨N,r,k N (Nat.le_refl _)⟩
  rintro ⟨n,r,a,b,k⟩
  exact patch_positive rule k.1 k.2.1 k.2.2

theorem bounded (rule : RouteRule) (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n r ps, ps.length≤275 ∧
      Patch (rotateState r (run s n)).board ps ∧ Fits s (extent ps) ∧ sight ps=true := by
  constructor
  · intro h
    obtain ⟨n,r,a,b,k⟩ := (tile_witness rule hs).mp h
    exact ⟨n,r,_,sample_length a b _,k⟩
  rintro ⟨n,r,ps,_,p,k,l⟩
  exact patch_positive rule p k l

#print axioms patch_positive
#print axioms late_tiles
#print axioms tile_witness
#print axioms bounded
end LangtonsAnt.Pigment.Frame
