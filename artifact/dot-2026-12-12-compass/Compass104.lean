import CompassData
import Meter104

/-!
# When can positions identify immediate 104-step translation?

Here n means n moves, recorded as n+1 consecutive positions beginning
at time zero. No statement denies eventual standard translation: the
two indistinguishable examples both translate from time one.
-/
namespace LangtonsAnt.Pigment.Compass
open Meter SpanRay
set_option maxHeartbeats 0
variable {R n : Nat} {f : FiniteState}

theorem known_moves (R n : Nat) :
    Known Moving R n ↔ Pocket.budget R≤n := known_exact moving_iff

theorem position_moves (R n : Nat) :
    (Blind Moving R n ↔ R≤3 ∧ Pocket.budget R≤n) ∧
    (Counted Moving R n ↔ R≤3 ∧ Pocket.budget R≤n) :=
  bound four short_returns moving_iff

theorem all_positions (R : Nat) : Whole Moving R ↔ R≤3 :=
  whole four short_returns moving_iff

theorem screen_known (l : Pocket.budget R≤n) (box : Bounded f.toState R) :
    oriented R n f.dir (steps f.toState n)=true ↔ Moving f.toState :=
  (oriented_iff l box).trans (moving_iff f).symm

theorem screen_blind (small : R≤3) (l : Pocket.budget R≤n) (box : Bounded f.toState R) :
    blind R n (steps f.toState n)=true ↔ Moving f.toState :=
  (blind_small short_returns small l box).trans (moving_iff f).symm

theorem indistinguishable (l : 4≤R) :
    ∃ (f g : FiniteState) (v : Point),
      f.black.Nodup ∧ g.black.Nodup ∧ f.black.length=17 ∧ g.black.length=17 ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      f.dir.right.right=g.dir ∧ readColor f.toState 0≠readColor g.toState 0 ∧
      (∀ k, (run f.toState k).pos=(run g.toState k).pos) ∧
      (∀ k, 0<k → (run f.toState k).dir=(run g.toState k).dir ∧
        readColor f.toState k=readColor g.toState k) ∧
      HighwayFrom f.toState 0 104 v ∧ PositionFrom g.toState 104 v ∧
      HighwayFrom g.toState 1 104 v ∧ ¬∃ u, HighwayFrom g.toState 0 104 u := by
  obtain ⟨f,g,h⟩ := equal_paths four l
  obtain ⟨v,a⟩ := (moving_iff f).mpr h.good
  exact ⟨f,g,v,h.left,h.right,h.lenL,h.lenR,h.boxL,h.boxR,h.flip,
    fun e => h.different (h.trace.initial.mp e),h.trace,
    fun _ t => ⟨h.trace.arrival t,h.trace.reads t⟩,a,h.trace.translated a,
    h.trace.continuation a,fun b => h.bad ((moving_iff g).mp b)⟩

#print axioms known_moves
#print axioms position_moves
#print axioms all_positions
#print axioms screen_known
#print axioms screen_blind
#print axioms indistinguishable
end LangtonsAnt.Pigment.Compass
