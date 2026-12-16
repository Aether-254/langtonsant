import BightFlight
import QuayOne

/-!
# A conditional two-mark attachment at arbitrarily distant records

The cofinal hypothesis refers only to the original trajectory. The
rotation, record height and trigger time may change with the bound.
-/
namespace LangtonsAnt.Pigment.Bight
open Palette Ledger Strata
open Buoy (place)
set_option maxHeartbeats 790000
variable {f : FiniteState} {s : State} {r : Direction} {o p : Point} {t N R : Nat}

theorem Edge.kept (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o)
    (a : weight p≤0) :
    (view r o (add f r o).toState t).board p=(view r o f.toState t).board p := by
  have h := shorten (e.same b).reads (by omega : t≤t+8)
  rw [view_bit,view_bit,(Fuse.route (s:=(add f r o).toState) (t:=f.toState)
    rfl rfl h).2.2]
  apply decide_eq_decide.mpr
  rw [add,List.mem_append]
  apply or_iff_left_of_imp
  intro k
  have y := beyond k
  rw [shifted] at y
  omega

theorem Edge.actual (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    Rear (view r o (add f r o).toState t).board ∧
    (view r o (add f r o).toState t).board (0,0)=false := by
  have a (p : Point) (h : weight p≤0) := e.kept b h
  rw [Rear,a (0,-1) (by decide),a (-1,-1) (by decide),a (-1,0) (by decide),
    a (-2,0) (by decide),a (-2,-1) (by decide),a (0,0) (by decide)]
  exact ⟨e.receipt,e.fresh b (by decide)⟩

theorem Edge.install (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o)
    (n : N≤t+8) (a : 2*(R:Int)≤level r o) :
    Dock.Extension f (add f r o) N R 2 :=
  (e.charge b).ext (e.same b) b n a

theorem Edge.late (e : Edge f.toState t r o) (a : 2*((norm f.pos:Int)+N)<level r o) :
    N<t := by
  have h := Graft.dist f.toState t
  rw [e.at_edge] at h
  change norm o≤norm f.pos+t at h
  have u := bounded r o
  omega

def Cofinal (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<level r o ∧ Edge s t r o

theorem Cofinal.direct (c : Cofinal f.toState) : Quay.Direct f 2 := by
  intro N R
  obtain ⟨t,r,o,b,e⟩ := c (2*Graft.radiusFor f N R)
  unfold Graft.radiusFor at b
  have n : N<t := e.late (by omega)
  exact ⟨add f r o,e.install (by omega) (by omega) (by omega)⟩

theorem Cofinal.crest (c : Cofinal f.toState) (h : Quay.Live f) :
    Tide.crest (trace f)≤f.black.length+2 :=
  c.direct.bound h

theorem obstructed (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<level r o → ¬Edge f.toState t r o := by
  apply Classical.byContradiction
  intro q
  apply a
  apply Cofinal.direct
  intro K
  apply Classical.byContradiction
  intro v
  exact q ⟨K,fun t r o h e => v ⟨t,r,o,h,e⟩⟩

#print axioms Edge.kept
#print axioms Edge.actual
#print axioms Edge.install
#print axioms Edge.late
#print axioms Cofinal.direct
#print axioms Cofinal.crest
#print axioms obstructed
end LangtonsAnt.Pigment.Bight
