import EchoLimit
import LedgerCheck

/-!
# Three-valued executable tests for fixed and bounded clocks

On a genuine sample with a valid cap C:
* some true: all realizations satisfy the target;
* some false: none do;
* none: both answers are possible, even with exactly C marks and the
  observed initial pose. These witnesses can depend on prefix length.

The permanent-unknown criterion uses only an upper bound C. Invoke
Limit.exact with C equal to the true initial count to remove slack.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger
set_option maxHeartbeats 0
variable {T P B C : Nat} {f : FiniteState}

def fixedTest (T P C : Nat) (xs : List Bool) : Option Bool :=
  verdict (clockTest T P C xs) (seek (fixed T P) T P C xs)

def rangeTest (T B C : Nat) (xs : List Bool) : Option Bool :=
  verdict (familyTest T B C xs) (anyClock (fixed T) T B C xs)

theorem fixed_complete (T : Nat) (p : 0<P) : Complete (Clock T P) (fixedTest T P) := by
  intro g c n d u
  exact ruling (Separates.pinned (Clock.separates p)) (Clock.invariant T P) (clock_event p)
    d u (clock_sound p u) (seek_iff p (fixed_iff p))

theorem range_complete (T B : Nat) : Complete (By T B) (rangeTest T B) := by
  intro g c n d u
  exact ruling (By.pinned T B) (By.invariant T B) family_event d u
    (family_sound u) (anyClock_iff (fun _ p => fixed_iff p))

theorem fixed_limit (p : 0<P) (d : f.black.Nodup) (u : f.black.length≤C) :
    Limit (Clock T P) (fixedTest T P) f C :=
  (fixed_complete T p).limit (Separates.pinned (Clock.separates p)) (Clock.invariant T P)
    (clock_event p) d u

theorem range_limit (d : f.black.Nodup) (u : f.black.length≤C) :
    Limit (By T B) (rangeTest T B) f C :=
  (range_complete T B).limit (By.pinned T B) (By.invariant T B) family_event d u

theorem fixed_exact_count (p : 0<P) (d : f.black.Nodup) :
    (∀ n, fixedTest T P f.black.length (tape f.toState n)=none) ↔
      Clock T P f.toState ∧ ∃ x∈f.black, ∀ k, (run f.toState k).pos≠x :=
  (fixed_limit p d (Nat.le_refl _)).exact

theorem range_exact_count (d : f.black.Nodup) :
    (∀ n, rangeTest T B f.black.length (tape f.toState n)=none) ↔
      By T B f.toState ∧ ∃ x∈f.black, ∀ k, (run f.toState k).pos≠x :=
  (range_limit d (Nat.le_refl _)).exact

#print axioms fixed_complete
#print axioms range_complete
#print axioms fixed_limit
#print axioms range_limit
#print axioms fixed_exact_count
#print axioms range_exact_count
end LangtonsAnt.Pigment.Echo
