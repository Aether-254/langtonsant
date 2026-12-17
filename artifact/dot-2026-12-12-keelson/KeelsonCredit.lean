import KeelsonDetour
import SparAnchor

/-!
# The ten-update separation and chart displacement

The pivot lies one unit west of the new record. Its earlier
contact occurs at least ten updates before that record, and its
mod-four clock constrains the signed horizontal displacement.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

theorem credit (z : Span f r t u o p) :
    (2*(X r p-X r o))%4=((u:Int)-t)%4 ∧
    ∃ i, t+i+10≤u ∧ weight (run (viewed f.toState t r o) i).pos=0 ∧
      X r p-X r o=(run (viewed f.toState t r o) i).pos.1+1 := by
  have e := z.eight
  let j := u-t-2
  have h : u=t+j+2 := by unfold j;omega
  obtain ⟨a,y⟩ := Spar.anchor z h
  obtain ⟨i,w,m⟩ := a.hit
  have x : place r o (run (viewed f.toState t r o) j).pos=place r p (-1,-1) :=
    (step_back (s:=f.toState) (t:=t) (r:=r) (o:=o) (j:=j) rfl).symm.trans y
  have v := congrArg (X r) x
  rw [(moved ..).1,(moved ..).1] at v
  simp only at v
  have b := a.residue
  exact ⟨by omega,i,by omega,by rw [m,a.level],by rw [m];omega⟩

theorem price (z : Span f r t u o p) (a : Reach (viewed f.toState t r o) D) :
    X r p-X r o≤1 ∨ 2*(X r p-X r o)+(D:Int)+8≤(u:Int)-t := by
  obtain ⟨i,h,g,x⟩ := (credit z).2
  have b := a i g
  omega

theorem local_cap (z : Span f r t u o p) (h : t+20≤u) :
    X r p-X r o≤1 ∨ 2*(X r p-X r o)+28≤(u:Int)-t :=
  by have v := price z (general z h);omega

#print axioms credit
#print axioms price
#print axioms local_cap
end LangtonsAnt.Pigment.Keelson
