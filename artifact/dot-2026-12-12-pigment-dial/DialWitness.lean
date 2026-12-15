import DialLock
import DialRecover

/-!
# An exact all-phase characterization

At each time try a rotated, translated chart. A match only needs
the startup position and clear queried stripes in those coordinates;
all relevant present black and white sites must agree exactly.
A single match is positive, and all late times match on every
finite-support standard orbit.
-/
namespace LangtonsAnt.Pigment.Dial
open Palette Seal
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {n : Nat} {r : Direction} {v : Point}

def Witness (s : State) (n : Nat) (i : Fin 104) (r : Direction) (v : Point) : Prop :=
  let u := translate v (rotateState r s)
  Fresh i u ∧ Seen i (run u n).board

def Found (s : State) (n : Nat) : Prop := ∃ i r v, Witness s n i r v

theorem Witness.sound (h : Witness s n i r v) : EventuallyStandard s := by
  obtain ⟨old,now⟩ := h
  obtain ⟨T,u,hu,hh⟩ := future old now
  have left := hh.translate (negPoint v)
  rw [translate_add,show addPoint (negPoint v) v=(0,0) by simp [addPoint,negPoint];omega,
    translate_zero] at left
  have back := left.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := u
  rcases hu with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

theorem Found.sound (h : Found s n) : EventuallyStandard s := by
  obtain ⟨_,_,_,w⟩ := h
  exact w.sound

theorem fresh_of_far {g : FiniteState}
    (x : v.1< -(radius g:Int)-1) (y : (radius g:Int)+4<v.2) :
    Fresh i (translate v g.toState) := by
  have b : norm g.toState.pos≤radius g := norm_le (s:=g) (p:=g.pos) (by simp [points])
  unfold norm at b
  refine ⟨by simp only [translate,addPoint];omega,by simp only [translate,addPoint];omega,?_⟩
  intro p l
  let q := subPoint p v
  have off : q∉g.black := by
    intro m
    have u := norm_le (s:=g) (List.mem_cons_of_mem _ m)
    unfold norm at u
    simp only [q,subPoint] at u
    rcases l with h|h
    · have a := stripe_x h;omega
    have a := stripe_y h;omega
  change decide (q∈g.black)=false
  exact decide_eq_false off

theorem every (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ (r : Direction) (T : Nat) (v : Point), ∀ (k : Nat) (i : Fin 104),
      Witness s (T+104*k+i.val) i r (v.1-2*(k:Int),v.2+2*(k:Int)) := by
  obtain ⟨r,t,h⟩ := align hs
  obtain ⟨f,e⟩ := finite_form (finiteSupport_rotate hf r)
  obtain ⟨g,z⟩ := finite_form (finiteSupport_run _ (finiteSupport_rotate hf r) t)
  let w := run (rotateState r s) t
  let K := radius f + radius g + norm w.pos + 5
  let a := w.pos.1 + 2*((K+6:Nat):Int)
  let b := w.pos.2 - 2*((K+6:Nat):Int)
  refine ⟨r,t+104*(K+6),(-a,-b),?_⟩
  intro k i
  let v : Point := (-a-2*(k:Int),-b+2*(k:Int))
  have early : Fresh i (translate v (rotateState r s)) := by
    rw [←e]
    apply fresh_of_far <;> simp only [v,a,b,K,norm] <;> omega
  have start : Fresh i (translate v w) := by
    change g.toState=w at z
    rw [←z]
    apply fresh_of_far <;> simp only [v,a,b,K,norm] <;> omega
  rw [show t+104*(K+6)+104*k+i.val=t+(104*(K+k+6)+i.val) by omega]
  refine ⟨early,?_⟩
  rw [run_add,translate_run]
  apply recover (h.translate v) start
  rw [translate_run]
  change addPoint v (run w (104*(K+k+6))).pos=(0,0)
  have p := (h.blocks (K+k+6)).2
  change (run w _).pos=(w.pos.1+_,w.pos.2-_) at p
  rw [p]
  apply Prod.ext <;> simp only [addPoint,v,a,b] <;> omega

theorem criterion (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n, Found s n := by
  constructor
  · intro h
    obtain ⟨r,T,v,g⟩ := every hf h
    exact ⟨_,0,r,_,g 0 0⟩
  exact fun ⟨_,e⟩ => e.sound

theorem settles (hf : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, Found s n ↔ EventuallyStandard s := by
  by_cases u : EventuallyStandard s
  · obtain ⟨r,T,v,g⟩ := every hf u
    refine ⟨T,?_⟩
    intro n j
    let i : Fin 104 := ⟨(n-T)%104,by omega⟩
    have e : n=T+104*((n-T)/104)+i.val := by unfold i;simp only;omega
    rw [e]
    exact ⟨fun h => h.sound,fun _ => ⟨i,r,_,g _ i⟩⟩
  exact ⟨0,fun _ _ => ⟨fun h => h.sound,fun e => (u e).elim⟩⟩

#print axioms Witness.sound
#print axioms fresh_of_far
#print axioms every
#print axioms criterion
#print axioms settles
end LangtonsAnt.Pigment.Dial
