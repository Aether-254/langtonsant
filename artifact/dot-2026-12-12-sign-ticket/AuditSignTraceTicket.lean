import SignTraceTicket

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket

open Bilateral.Active Bilateral.Active.Focus

example {s : State} (hs : Supply s) (t : Nat) (hb : readColor s t=true) :
    front hs (t+1)=front hs t :=
  on_black (spec hs _) (spec hs _) hb

example {s : State} (hs : Supply s) (t j : Nat)
    (hw : readColor s t=false) (hn : Next s t j) :
    front hs (t+1)=max (front hs t) (j+1) :=
  on_white (spec hs _) (spec hs _) hw hn

example {s : State} (hs : Supply s) (t : Nat) :
    max (front hs t) (t+1)<front hs (t+1) ↔ ∃ j, Record s t j :=
  leap (spec hs _) (spec hs _)

example {s : State} (hs : Supply s) :
    ¬Moves s ↔ ∀ M, ∃ V, ∀ t, V≤t → t+M<front hs t :=
  (growth hs).symm

#print axioms now
#print axioms Due.ink
#print axioms Due.used
#print axioms due
#print axioms Due.unique
#print axioms offset
#print axioms soon_iff
#print axioms At.bound
#print axioms At.empty
#print axioms At.unique
#print axioms At.horizon
#print axioms At.least
#print axioms At.slice
#print axioms exists_at
#print axioms at_iff
#print axioms spec
#print axioms Due.keep
#print axioms Due.extend
#print axioms created
#print axioms new_iff
#print axioms step
#print axioms black
#print axioms white
#print axioms distinct
#print axioms At.le
#print axioms At.update
#print axioms simple
#print axioms on_black
#print axioms no_return
#print axioms on_white
#print axioms Record.start
#print axioms Record.finish
#print axioms leap
#print axioms rise
#print axioms mono
#print axioms first_use
#print axioms compare
#print axioms growth
#print axioms charge
#print axioms window
#print axioms periodic
#print axioms bounded
#print axioms first_up
#print axioms next_up
#print axioms records
#print axioms dichotomy
#print axioms long
#print axioms old_ink
#print axioms Record.clock
#print axioms finite

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
