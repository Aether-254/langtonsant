import MaskedAgreement
import SingleFlipReduction
import BlankHighway

/-!
# The two highway return tiles

Use the ordinary standard block and the first collision block of
ObstacleChain. The short checks are restated locally so this packet
does not need the variable-obstacle chain. Their role here is to
expose contact time as well as the strict protected half-plane.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0

def port : Point := (-4,-4)
def jump (b : Bool) : Point := if b then (-8,-8) else (-2,-2)
def undo (b : Bool) : Point := if b then (8,8) else (2,2)
def delay (b : Bool) : Nat := if b then 548 else 104
def base (b : Bool) : FiniteState :=
  if b then {highwaySeed with black := toggleCells highwaySeed.black port} else highwaySeed

def bounds (lo : Int) : Nat → FiniteState → Bool
  | 0,_ => true
  | n+1,s => decide (lo≤weight s.pos ∧ weight s.pos≤0) && bounds lo n s.step

theorem valid {lo : Int} {n : Nat} {s : FiniteState} (h : bounds lo n s=true) :
    ∀ j, j<n → lo≤weight (run s.toState j).pos ∧ weight (run s.toState j).pos≤0 := by
  induction n generalizing s with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j =>
      have hh := ih h.2 j (by omega)
      rw [FiniteState.toState_step] at hh
      change _ ≤ weight (run (run s.toState 1) j).pos ∧ weight (run (run s.toState 1) j).pos ≤ _ at hh
      rw [←run_add] at hh
      simpa only [Nat.add_comm 1 j] using hh

structure Facts : Prop where
  quiet : bounds (-11) 104 highwaySeed=true
  loud : bounds (-23) 548 (base true)=true
  contact : ((base true).run 108).pos=port
  restart : checkAgreement (-16) ((base true).run 548) (highwaySeed.translate (jump true))=true

theorem Facts.weighted (d : Facts) (b : Bool) (j : Nat) (l : j<delay b) :
    weight (jump b)-7≤weight (run (base b).toState j).pos ∧
    weight (run (base b).toState j).pos≤0 := by
  cases b
  · exact valid d.quiet j l
  exact valid d.loud j l

theorem Facts.entry (d : Facts) (b : Bool) :
    AgreesBelow (weight (jump b)) (run (base b).toState (delay b))
      (translate (jump b) highwaySeed.toState) := by
  cases b
  · exact highwaySeed_certificate.restart
  have q := checkAgreement_sound d.restart
  rw [FiniteState.toState_run,FiniteState.toState_translate] at q
  exact q

theorem Facts.reached (d : Facts) :
    (run (base true).toState 108).pos=port := by
  have path (f : FiniteState) (n : Nat) : (run f.toState n).pos=(f.run n).pos := by
    rw [←FiniteState.toState_run];rfl
  exact (path _ _).trans d.contact

#print axioms Facts.weighted
#print axioms Facts.entry
#print axioms Facts.reached
end LangtonsAnt.Pigment.Tiles
