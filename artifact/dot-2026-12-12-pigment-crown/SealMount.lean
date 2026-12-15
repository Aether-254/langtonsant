import SealChart

/-!
# Literal chart placement on an arbitrary orbit

A chart is placed after a quarter-turn and a translation of the
coordinate system. On a standard finite orbit a single orientation
works, and the translating placement moves by exactly (2,−2)
per 104 updates in that orientation.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette
set_option maxHeartbeats 0
variable {s : State} {ps : List Point} {n m : Nat} {r : Direction} {v : Point}

def Mounted (ps : List Point) (s : State) (n : Nat) (r : Direction) (v : Point) : Prop :=
  let u := translate v (rotateState r s)
  Fresh u 0 0 ∧ Reports (run u n).board 0 0 ps

def Placed (ps : List Point) (s : State) (n : Nat) : Prop :=
  ∃ r v, Mounted ps s n r v

theorem Chart.locks (c : Chart ps) (h : Mounted ps s n r v) :
    (run (translate v (rotateState r s)) n).pos=(0,0) ∧
    Track (run (translate v (rotateState r s)) n) := by
  obtain ⟨old,obs⟩ := h
  obtain ⟨p,d,z⟩ := (badge_iff old obs).mp c.pass
  exact ⟨p,track_of_seed d (by rw [p];exact z)⟩

theorem Chart.sound (c : Chart ps) (h : Placed ps s n) : EventuallyStandard s := by
  obtain ⟨r,v,old,obs⟩ := h
  obtain ⟨T,u,hu,hh⟩ := positive old obs c.pass
  have left := hh.translate (negPoint v)
  rw [translate_add,show addPoint (negPoint v) v=(0,0) by simp [addPoint,negPoint];omega,
    translate_zero] at left
  have back := left.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := u
  rcases hu with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

theorem Chart.reads (c : Chart ps) (h : Placed ps s n) (i : Nat) :
    readColor s (n+i)=hue i := by
  obtain ⟨r,v,ev⟩ := h
  have u := (c.locks ev).2.reads i
  rw [translate_run,translate_readColor,rotate_run,rotate_readColor] at u
  unfold readColor at u ⊢
  rw [run_add]
  exact u

private theorem same_slot (c : Chart ps) (a : Placed ps s n) (b : Placed ps s m)
    (le : n≤m) : n%104=m%104 := by
  have period (i : Nat) : hue (m-n+i)=hue i := by
    rw [←c.reads a,show n+(m-n+i)=m+i by omega,c.reads b]
  have q := hue_minimal period
  omega

theorem Chart.slot (c : Chart ps) (a : Placed ps s n) (b : Placed ps s m) :
    n%104=m%104 := by
  by_cases le : n≤m
  · exact same_slot c a b le
  exact (same_slot c b a (by omega)).symm

theorem Track.translate (h : Track s) (v : Point) : Track (LangtonsAnt.translate v s) := by
  refine ⟨h.heading,?_⟩
  intro i
  rw [translate_readColor];exact h.reads i

theorem Fresh.translate {X Y : Int} (h : Fresh s X Y)
    (vx : v.1= -X) (vy : v.2= -Y) : Fresh (LangtonsAnt.translate v s) 0 0 := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨by simp only [LangtonsAnt.translate,addPoint];omega,
    by simp only [LangtonsAnt.translate,addPoint];omega,?_⟩
  intro p l
  exact c (subPoint p v) (by simp only [Lines,subPoint] at l ⊢;omega)

theorem Chart.regular (c : Chart ps) (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ (r : Direction) (T : Nat) (v : Point), ∀ k : Nat,
      Mounted ps s (T+104*k) r (v.1-2*(k:Int),v.2+2*(k:Int)) := by
  obtain ⟨r,t,h⟩ := align hs
  obtain ⟨f,e⟩ := finite_form (finiteSupport_rotate hf r)
  obtain ⟨g,z⟩ := finite_form (finiteSupport_run _ (finiteSupport_rotate hf r) t)
  let w := run (rotateState r s) t
  let K := radius f + radius g + norm w.pos + 4
  let a := w.pos.1 + 2*((K+4:Nat):Int)
  let b := w.pos.2 - 2*((K+4:Nat):Int)
  refine ⟨r,t+104*(K+4),(-a,-b),?_⟩
  intro k
  let X := w.pos.1+2*((K+k+4:Nat):Int)
  let Y := w.pos.2-2*((K+k+4:Nat):Int)
  let v : Point := (-a-2*(k:Int),-b+2*(k:Int))
  have vx : v.1= -X := by unfold v a X;omega
  have vy : v.2= -Y := by unfold v b Y;omega
  have early : Fresh (rotateState r s) X Y := by
    rw [←e]
    exact Fresh.of_fits (fits_iff.mpr (Nat.le_refl (2*radius f)))
      (by unfold X K norm;omega) (by unfold Y K norm;omega)
  have start : Fresh w X Y := by
    change g.toState= w at z
    rw [←z]
    exact Fresh.of_fits (fits_iff.mpr (Nat.le_refl (2*radius g)))
      (by unfold X K norm;omega) (by unfold Y K norm;omega)
  have eq : t+104*(K+4)+104*k=t+104*(K+k+4) := by omega
  rw [eq]
  refine ⟨early.translate vx vy,?_⟩
  rw [run_add,translate_run]
  apply c.visible (h.translate v) (start.translate vx vy)
  rw [translate_run]
  change addPoint v (run w (104*(K+k+4))).pos=(0,0)
  have pos : (run w (104*(K+k+4))).pos=(X,Y) := (h.blocks (K+k+4)).2
  rw [pos]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem Chart.criterion (c : Chart ps) (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n, Placed ps s n := by
  constructor
  · intro h
    obtain ⟨r,T,v,g⟩ := c.regular hf h
    exact ⟨_,r,_,g 0⟩
  exact fun ⟨_,h⟩ => c.sound h

#print axioms Chart.locks
#print axioms Chart.sound
#print axioms Chart.reads
#print axioms Chart.slot
#print axioms Chart.regular
#print axioms Chart.criterion
end LangtonsAnt.Pigment.Seal
