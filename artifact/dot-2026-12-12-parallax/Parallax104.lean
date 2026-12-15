import ParallaxData
import Meter104

/-!
# Exact feasibility by both radius and initial black-count cap

Only positions are recorded. The supplied R and C are upper
bounds. The result specifies precisely when some finite observation
works; it is not a claim that the stated sufficient horizon is
minimal for every fixed pair of bounds.
-/
namespace LangtonsAnt.Pigment.Parallax
open Compass Meter SpanRay
set_option maxHeartbeats 0
variable {R C n : Nat} {f : FiniteState}

theorem physical (R C : Nat) :
    (Motion Moving R C (Pocket.budget R) ↔ possible R C) ∧
    ((∃ m, Motion Moving R C m) ↔ possible R C) ∧
    (Full Moving R C ↔ possible R C) :=
  criterion accounted witnesses moving_iff

theorem physical_test (ok : possible R C) (l : Pocket.budget R≤n) (d : f.black.Nodup)
    (cap : f.black.length≤C) (box : Bounded f.toState R) :
    test R n (steps f.toState n)=true ↔ Moving f.toState :=
  (test_iff accounted ok l d cap box).trans (moving_iff f).symm

def Conflict (R C : Nat) : Prop :=
  ∃ f g : FiniteState, f.black.Nodup ∧ g.black.Nodup ∧
    f.black.length=g.black.length ∧ f.black.length≤C ∧
    Bounded f.toState R ∧ Bounded g.toState R ∧
    (∀ k, (run f.toState k).pos=(run g.toState k).pos) ∧
    Moving f.toState ∧ ¬Moving g.toState

theorem least_pair (big : 4≤R) :
    ∃ f g : FiniteState, f.black.Nodup ∧ g.black.Nodup ∧
      f.black.length=critical R ∧ g.black.length=critical R ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      f.dir.right.right=g.dir ∧ TraceEq f.toState g.toState ∧
      (∃ v, HighwayFrom f.toState 0 104 v ∧ HighwayFrom g.toState 1 104 v) ∧
      ¬Moving g.toState := by
  obtain ⟨f,g,h⟩ := edge_pair witnesses big
  obtain ⟨v,a⟩ := (moving_iff f).mpr h.good
  exact ⟨f,g,h.left,h.right,h.lenL,h.lenR,h.boxL,h.boxR,h.flip,h.trace,
    ⟨v,a,h.trace.continuation a⟩,fun b => h.bad ((moving_iff g).mp b)⟩

theorem first_ambiguity (R C : Nat) : Conflict R C ↔ 4≤R ∧ critical R≤C := by
  constructor
  · rintro ⟨f,g,d,e,t,l,b,c,p,yes,no⟩
    have impossible : ¬possible R C := by
      intro a
      obtain ⟨u,h⟩ := (physical R C).2.2.mpr a
      have x := (h f d l b).mpr yes
      have eq : (fun k => (run f.toState k).pos)=(fun k => (run g.toState k).pos) := funext p
      rw [t,eq] at x
      exact no ((h g e (by omega) c).mp x)
    unfold possible at impossible
    omega
  rintro ⟨big,l⟩
  obtain ⟨f,g,h⟩ := edge_pair witnesses big
  exact ⟨f,g,h.left,h.right,h.lenL.trans h.lenR.symm,by rw [h.lenL];exact l,h.boxL,h.boxR,
    h.trace,(moving_iff f).mpr h.good,fun q => h.bad ((moving_iff g).mp q)⟩

#print axioms physical
#print axioms physical_test
#print axioms least_pair
#print axioms first_ambiguity
end LangtonsAnt.Pigment.Parallax
