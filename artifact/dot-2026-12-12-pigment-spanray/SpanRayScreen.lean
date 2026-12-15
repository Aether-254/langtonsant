import SpanZone
import MeterDecide

/-!
# Exact observation of an immediate read stream in a bounded box

All initial ink is within Chebyshev distance R from the starting
head. The list of black sites, the head itself and its heading are
not inputs to the color-screening function.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Fuse Seal Meter
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {n R : Nat} {b : Board}

theorem Bounded.change (h : Bounded s R) (r : Direction) (v : Point) :
    Bounded (translate v (rotateState r s)) R := by
  intro p hblack
  have a := h (rotatePoint (inverseRotation r) (subPoint p v)) hblack
  cases r <;>
    simp only [Near,translate,rotateState,rotatePoint,addPoint,inverseRotation,subPoint] at a ⊢ <;>
    omega

theorem normalize (s : State) (i : Fin 104) :
    ∃ r v b, translate v (rotateState r s)=Dial.candidate i b := by
  let r := rotateDir (dir i) (inverseRotation s.dir)
  let v := subPoint (point i) (rotatePoint r s.pos)
  have x : addPoint v (rotatePoint r s.pos)=point i := by
    apply Prod.ext <;> simp only [addPoint,subPoint,v] <;> omega
  have a : rotateDir r s.dir=dir i := by
    unfold r
    cases s.dir <;> cases dir i <;> rfl
  refine ⟨r,v,(translate v (rotateState r s)).board,?_⟩
  simp only [translate,rotateState,Dial.candidate,x,a]

theorem force (hf : FrontOK) (hr : RaysOK) (big : 7≤R) (long : horizon R≤n)
    (old : Bounded (Dial.candidate i b) R) (w : Window (Dial.candidate i b) i n) :
    Reads i b := by
  have equal := (phase_prefix (b:=b) (i:=i) (n:=n)).mp w
  apply reads_iff.mpr
  apply copies_iff.mpr
  intro p a
  by_cases inside : Near (point i) R p
  · obtain ⟨k,l,e⟩ := in_time hf hr big a inside
    rw [←e]
    exact equal k (by omega)
  have blank : b p=false := Bool.eq_false_iff.mpr (fun c => inside (old _ c))
  have miss : (face i).board p=false := Bool.eq_false_iff.mpr (fun c =>
    inside (mask_inside big (mem_mask.mpr ⟨a,c⟩)))
  rw [blank,miss]

theorem forced (hf : FrontOK) (hr : RaysOK) (big : 7≤R) (long : horizon R≤n)
    (old : Bounded s R) (w : Window s i n) : Signal s i := by
  obtain ⟨r,v,c,e⟩ := normalize s i
  have a := old.change r v
  have m := w.change r v
  rw [e] at a m
  have h : Signal (Dial.candidate i c) i := force hf hr big long a m
  rw [←e] at h
  intro k
  have x := h k
  rw [translate_readColor,rotate_readColor] at x
  exact x

def screen (xs : List Bool) : Bool :=
  (List.finRange 104).any fun i => xs == motif i xs.length

theorem screen_iff :
    screen (sample s n)=true ↔ Segment s n := by
  have size : (sample s n).length=n := by simp [sample]
  simp only [screen,size,List.any_eq_true,List.mem_finRange,true_and,beq_iff_eq,motif_iff]
  rfl

theorem possible (hf : FrontOK) (hr : RaysOK) (big : 7≤R) (long : horizon R≤n)
    (old : Bounded s R) :
    screen (sample s n)=true ↔ Immediate s := by
  rw [screen_iff]
  constructor
  · rintro ⟨i,w⟩
    exact ⟨i,forced hf hr big long old w⟩
  rintro ⟨i,h⟩
  exact ⟨i,fun k _ => h k⟩

#print axioms Bounded.change
#print axioms normalize
#print axioms force
#print axioms forced
#print axioms screen_iff
#print axioms possible
end LangtonsAnt.Pigment.SpanRay
