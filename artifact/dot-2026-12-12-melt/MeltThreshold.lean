import MeltVerified
import LedgerChoice

/-!
# Even exact ink count and the starting pose do not shorten the cutoff

The clock statement concerns one specified onset and lag, not arbitrary
eventual standardness.
-/
namespace LangtonsAnt.Pigment.Melt
open Ledger
set_option maxHeartbeats 790000

theorem deadline (n : Nat) : Covered edited n ↔ 148≤n := by
  constructor
  · intro p
    exact Nat.le_of_not_lt fun l => coverage.2.2 (p.mono (by omega))
  exact coverage.2.1.mono

theorem fixed_count (n : Nat) :
    (∀ g : FiniteState, g.black.Nodup → g.black.length=10 →
      Fuse.Same g.toState edited.toState n → EqualReads g.toState edited.toState) ↔ 148≤n := by
  have d : edited.black.Nodup := fresh sample.high sample.2.1
  change (∀ g : FiniteState, g.black.Nodup → g.black.length=edited.black.length →
    Fuse.Same g.toState edited.toState n → EqualReads g.toState edited.toState) ↔ _
  rw [exact_count (stream _) (respects _) d,and_iff_right (show EqualReads edited.toState edited.toState from fun _ => rfl)]
  exact deadline n

theorem anchored (n : Nat) :
    Detailed (Clock 394 104) edited n ↔ 148≤n := by
  have d : edited.black.Nodup := fresh sample.high sample.2.1
  obtain ⟨v,_,h,_⟩ := standard.2.2
  have c : Clock 394 104 edited.toState := ⟨v,h⟩
  have pin : Pinned (Clock 394 104) := Separates.pinned (Clock.separates (by decide))
  rw [detailed pin d,and_iff_right c]
  exact deadline n

theorem fixed_pose (n : Nat) :
    Detailed (fun s => EqualReads s edited.toState) edited n ↔ 148≤n := by
  have d : edited.black.Nodup := fresh sample.high sample.2.1
  rw [detailed (stream _) d,and_iff_right (show EqualReads edited.toState edited.toState from fun _ => rfl)]
  exact deadline n

#print axioms deadline
#print axioms fixed_count
#print axioms anchored
#print axioms fixed_pose
end LangtonsAnt.Pigment.Melt
