import SnowTwinAxes

/-!
# Physical splices of two outward spirals

The diagonal splice requires two arms, while the axial splice only
requires one arm and a prefix coil. No regularity of the board outside
the stored finite prefixes is assumed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
open Ink Survey

structure Arm (s : Trace) (d : Bool) : Prop where
  front : ∀ z, s.hit z → u d z<u d s.head.pos
  face : s.head.dir=north d

variable {s t : Trace} {d e : Bool} {x y : Int} {k l m B : Nat}

theorem arm (k m : Nat) : ∃ t d, Arm t d ∧
    t.n=2*(k*k+m)+2*k ∧ t.cost=k*k+m := by
  obtain ⟨s,d,x,y,h,hn,hc⟩ := coils k
  obtain ⟨t,ht⟩ := h.outbound (k+m)
  refine ⟨t,d,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have he : u d t.head.pos=x+2*↑(k+m) := ht.pose.a
    rcases ht.band _ hz with hh|hh
    · have := (h.box _ hh).2.1
      omega
    · rw [he];exact hh.2.1
  · simpa [lead,forward] using ht.pose.dir
  · rw [ht.time,hn,Nat.mul_assoc 2 k k]
    omega
  · rw [ht.paint]
    simp only [bill,ite_true]
    omega

theorem pair (hs : Arm s d) (ht : Arm t e) :
    ∃ w, Seamed s t w (diagonal d e s.head.pos t.head.pos) := by
  refine seam (diag_center _ _ _ _).symm ?_ ?_ ?_ ?_
  · rw [hs.face,ht.face,diag_face]
  · exact fun h => Int.lt_irrefl _ (hs.front _ h)
  · exact fun h => Int.lt_irrefl _ (ht.front _ h)
  · intro z hz hh
    have hu := hs.front _ hh
    rw [diag_u] at hu
    have := ht.front z hz
    omega

theorem side_pair (hs : Ready s d x y k) (ht : Arm t e) :
    ∃ w, Joined s t w (axial d e s.head.pos t.head.pos) := by
  refine join ?_ ?_ ?_
  · rw [ht.face,←axis_face,axis_center]
  · rw [hs.pose.dir,ht.face,axis_face]
  · intro z hz hh
    have hv := (hs.box _ hh).2.2.1
    have he : v d s.head.pos=y := hs.pose.b
    rw [axis_v] at hv
    have := ht.front z hz
    omega

theorem odd_trace (h : k*k+l*l≤B) :
    ∃ w : Trace, w.n=2*B+2*(k+l)+1 ∧ w.cost=B := by
  obtain ⟨s,d,hs,hn,hc⟩ := arm k (B-(k*k+l*l))
  obtain ⟨t,e,ht,hm,hd⟩ := arm l 0
  obtain ⟨w,hw⟩ := pair hs ht
  have := hw.time
  have := hw.cost
  exact ⟨w,by omega,by omega⟩

theorem even_trace (h : k*k+l*l≤B+k) :
    ∃ w : Trace, w.n=2*B+2*(k+l) ∧ w.cost=B := by
  obtain ⟨s,d,x,y,hs,hn,hc⟩ := coils k
  obtain ⟨t,e,ht,hm,hd⟩ := arm l (B+k-(k*k+l*l))
  obtain ⟨w,hw⟩ := side_pair hs ht
  rw [Nat.mul_assoc 2 k k] at hn
  have := hw.time
  have := hw.cost
  exact ⟨w,by omega,by omega⟩

def Witness (B n : Nat) : Prop :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
    (∀ p∈f.black, Seen f.toState n p) ∧
    (∀ i, i<n → First f.toState i) ∧
    reach f.toState n=n ∧ white f.toState n+B=n

theorem of_trace {n : Nat} (hw : ∃ w : Trace, w.n=n ∧ w.cost=B) : Witness B n := by
  obtain ⟨w,rfl,rfl⟩ := hw
  exact ⟨w.seed,w.clean,rfl,w.used,w.fresh,w.counts⟩

theorem odd (h : k*k+l*l≤B) : Witness B (2*B+2*(k+l)+1) := of_trace (odd_trace h)

theorem even (h : k*k+l*l≤B+k) : Witness B (2*B+2*(k+l)) := of_trace (even_trace h)

#print axioms arm
#print axioms pair
#print axioms side_pair
#print axioms odd
#print axioms even
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
