import JettyData
import JettyRoom

/-!
# The four sharp deadlines for subcritical ink
-/
namespace LangtonsAnt.Pigment.Jetty
open Dock
set_option maxHeartbeats 700000

theorem zero : Sharp 0 2 :=
  deadline (ns:=[]) small.1 (by decide) rfl realize.1

theorem one : Sharp 1 38 :=
  deadline (ns:=[121]) small.2.1 (by decide) rfl realize.2.1

theorem two : Sharp 2 106 :=
  deadline (ns:=[121,163]) small.2.2 (by decide) rfl realize.2.2.1

theorem last : Sharp 3 918 :=
  deadline (ns:=[121,163,204]) three (by decide) rfl realize.2.2.2

theorem early {s : State} {ps : List Point} (h : Ahead s 919)
    (p : Covers s 918 ps) : 4≤ps.length :=
  lower three h (by decide) p

theorem necessary {s : State} {ps : List Point} (h : Protected s)
    (p : Covers s 918 ps) : 4≤ps.length :=
  early (permanent h 919) p

theorem finite {f : FiniteState} (h : Protected f.toState) : 4≤f.black.length :=
  necessary h (full f _)

#print axioms zero
#print axioms one
#print axioms two
#print axioms last
#print axioms early
#print axioms necessary
#print axioms finite
end LangtonsAnt.Pigment.Jetty
