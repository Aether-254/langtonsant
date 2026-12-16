import VentWindow
import CoveColumn

namespace LangtonsAnt.Twelve.Energy.Vent
open Sill DiagonalStrip EastExcursionReplay

variable {s : State} {X D B : Int} {n i a t : Nat} {rows : Nat → Item}

/-- At the cut, a waiting western episode can enter east or descend
from above, but cannot be in the middle of a northward transfer. -/
structure At (s : State) (D X B : Int) (rows : Nat → Item) (n i t : Nat) : Prop where
  index : i<n
  frame : Frame s X B t
  region : Zone s D X B (rows i) t
  location : Cove.Here s X B (rows i) t
  entry : (run s t).pos.1=X → (run s t).dir=.east ∨ (run s t).dir=.south

def Progress (s : State) (D B : Int) (rows : Nat → Item) (n t : Nat) : Prop :=
  ∃ X i v, t < v ∧ At s D X B rows n i v

theorem Progress.earlier {u : Nat} (h : Progress s D B rows n t) (hu : u ≤ t) :
    Progress s D B rows n u := by
  obtain ⟨X,i,v,hv,ha⟩ := h
  exact ⟨X,i,v,by omega,ha⟩

def TopOK (n : Nat) (rows : Nat → Item) (i a : Nat) : Prop :=
  let r := rows i
  (phase r = 0 → a.testBit 12=true ∧ r.top.testBit a=true) ∧
  (phase r = 0 ∨ phase r = 3 → r.top.testBit (a ^^^ 2^12)=true) ∧
  (phase r = 1 → ∃ j, j<n ∧ phase (rows j)=2 ∧ (rows j).z=r.z ∧
    (rows j).top.testBit (a ^^^ 2^12)=true)

theorem left_top (h : left n rows (rows i) = true) (ha : a < 8192)
    (hs : (inputs (rows i) (tailSig (rows i).z) 12).testBit a=true)
    (hb : a.testBit 12=true) : TopOK n rows i a := by
  let r := rows i
  have hm : (over r).testBit a=true := by
    rw [over,Nat.testBit_and,guardBits_test ha hb,Bool.and_true]
    exact hs
  have hoff : over r ≠ 0 := by intro e;simp [e] at hm
  change left n rows r=true at h
  have ht := (Bool.and_eq_true_iff.mp h).2
  constructor
  · intro hp
    change phase r=0 at hp
    simp only [hp,show ¬(0:Nat)=2 by decide,show ¬(0:Nat)=1 by decide,↓reduceIte,
      Bool.and_eq_true,bne_self_eq_false,Bool.false_or,beq_iff_eq] at ht
    have h' := congrArg (fun b => Nat.testBit b a) ht.2
    simp only [Nat.testBit_and,hm,Bool.true_and] at h'
    exact ⟨hb,h'⟩
  constructor
  · intro hp
    have h0 : phase r ≠ 2 := by unfold r;omega
    have h1 : phase r ≠ 1 := by unfold r;omega
    rw [ite_eq_right h0,ite_eq_right h1] at ht
    exact Cove.high_sound (Bool.and_eq_true_iff.mp ht).1 ha hs hb
  · intro hp
    change phase r=1 at hp
    rw [ite_eq_right (show phase r ≠ 2 by omega),ite_eq_left hp] at ht
    simp only [Bool.or_eq_true,beq_iff_eq,hoff,false_or,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨latch r,ht.1.1.1,ht.1.1.2,ht.1.2,Cove.high_sound ht.2 ha hs hb⟩

private theorem enter (h : At s D X B rows n i t)
    (hx : (run s t).pos.1=X) (hh : B+12 < weight (run s t).pos) :
    (run s (t+1)).pos.1 < X ∨
    ((run s (t+1)).pos.1=X ∧ (run s (t+1)).dir=.south ∧ B+12 < weight (run s (t+1)).pos) := by
  have g := h.region.rim
  have hw := h.region.range
  have hp := g.axis.trans (axisParity_run s t).symm
  have hc := g.cap t (by omega)
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  rcases h.entry hx with hd|hd
  · simp only [axisParity,hd,Direction.horizontal,ite_true] at hp
    have hv := (g.crest (t:=t) (by omega) (by omega)).2
    have he : (run s (t+1)).dir=.south := by
      change turn ((run s t).board (run s t).pos) (run s t).dir = _
      rw [hd,hv];rfl
    rw [hm,he]
    simp only [weight,move] at hp hh ⊢
    exact .inr ⟨hx,trivial,by omega⟩
  · simp only [axisParity,hd,Direction.horizontal,Bool.false_eq_true,ite_false] at hp
    have hv := g.down (by omega) (by omega) hd
    have he : (run s (t+1)).dir=.west := by
      change turn ((run s t).board (run s t).pos) (run s t).dir = _
      rw [hd,hv];rfl
    rw [hm,he]
    left;simp only [move];omega

theorem At.wait (h : At s D X B rows n i t) (w : Cove.Waiting s X B (rows i) t a)
    (hstep : (run s t).pos.1 < X ∨ B+12 < weight (run s t).pos) :
    Progress s D B rows n t := by
  have hnext : Cove.Behind X B (run s (t+1)) ∧
      ((run s (t+1)).pos.1=X → (run s (t+1)).dir=.east ∨ (run s (t+1)).dir=.south) := by
    rcases w.xpos with hw|⟨hx,_⟩
    · by_cases he : (run s (t+1)).pos.1 < X
      · exact ⟨.inl he,fun _ => by omega⟩
      have ht := eastEntry_positions (cut:=X-1) (s:=s) (t:=t) ⟨by omega,by omega⟩
      exact ⟨.inr ⟨by omega,.inl ht.2.2⟩,fun _ => .inl ht.2.2⟩
    · rcases enter h hx (by omega) with hl|⟨hl,hd,hh⟩
      · exact ⟨.inl hl,fun _ => by omega⟩
      exact ⟨.inr ⟨hl,.inr hh⟩,fun _ => .inr hd⟩
  have g := h.region
  have hh := g.range
  have f' := g.step_to h.frame (by have := hnext.1; unfold Cove.Behind at this;omega)
  have hc : ColMask X B (run s (t+1)).board a := by
    intro z hz h₁ h₂
    change flip (run s t).board (run s t).pos z = _
    rw [flip_other _ (by intro he;subst z;omega)]
    exact w.col _ hz h₁ h₂
  have hw : (run s t).pos.1 < X+1 := by have := w.xpos;unfold Cove.Behind at this;omega
  obtain ⟨k,hf,hbit⟩ := w.bit
  refine ⟨X,i,t+1,by omega,h.index,f',g.later (by omega),⟨a,Or.inr
    ⟨w.small,hc,w.tape.west hw,hnext.1,k,?_,hbit⟩⟩,hnext.2⟩
  rcases hstep with hw'|hh'
  · exact flagAdvance hf f' (Nat.le_refl _) hw'
  · exact Cove.highFlag hf hh'

#print axioms At.wait
end LangtonsAnt.Twelve.Energy.Vent
