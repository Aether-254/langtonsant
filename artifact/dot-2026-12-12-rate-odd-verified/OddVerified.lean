import OddChecked
import OddMismatch

/-!
# Minimum positive eventual record period and finite-window separation.
-/
namespace LangtonsAnt.FinitePassage.Span

open Pulse

variable {s : State} {a b c d : Int} {U q : Nat}

theorem SignalCycle.minimum25 (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) : 25≤q :=
  Odd.checked23.period_lower h hs hq

theorem no_23_train (hs : InkRectangle s a b c d) (t : Nat) :
    ¬View.Gaps ⟨s,a,b,c,d⟩ t 23 52 :=
  Odd.checked23.no_train hs

theorem no_23_window (hs : InkRectangle s a b c d) (t p : Nat) :
    0<Odd.errors ⟨s,a,b,c,d⟩ t p 1219 :=
  Odd.checked23.no_long (v:=⟨s,a,b,c,d⟩) hs t p

theorem distance_23 (hs : InkRectangle s a b c d) (t p n : Nat) :
    n/161≤Odd.errors ⟨s,a,b,c,d⟩ t p n+8 :=
  Odd.checked23.uniform (v:=⟨s,a,b,c,d⟩) hs t p n

theorem distance_23_broad (hs : InkRectangle s a b c d) (t p n : Nat)
    (hx : 23≤width s a b t) (hy : 23≤width (rotateState .east s) c d t) :
    n/161≤Odd.errors ⟨s,a,b,c,d⟩ t p n :=
  Odd.checked23.broad (v:=⟨s,a,b,c,d⟩) hs ⟨hx,hy⟩ p n

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.minimum25
#print axioms LangtonsAnt.FinitePassage.Span.no_23_train
#print axioms LangtonsAnt.FinitePassage.Span.no_23_window
#print axioms LangtonsAnt.FinitePassage.Span.distance_23
#print axioms LangtonsAnt.FinitePassage.Span.distance_23_broad
