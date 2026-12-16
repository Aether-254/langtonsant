import DinghyChain
import LedgerChoice

/-!
# Observation threshold for the specific final board

A fixed lag and onset are pinned read predicates. This threshold
does not test eventual standardness with unconstrained onset.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Ledger
set_option maxHeartbeats 800000

theorem fixed_count (n : Nat) :
    (∀ g : FiniteState, g.black.Nodup → g.black.length=5 →
      Fuse.Same g.toState edited.toState n → EqualReads g.toState edited.toState) ↔ 223≤n := by
  change (∀ g : FiniteState, g.black.Nodup → g.black.length=edited.black.length →
    Fuse.Same g.toState edited.toState n → EqualReads g.toState edited.toState) ↔ _
  rw [exact_count (stream _) (respects _) paid.distinct,
    and_iff_right (show EqualReads edited.toState edited.toState from fun _ => rfl)]
  exact (deadlines n).2

theorem anchored (n : Nat) :
    Detailed (Clock 367 104) edited n ↔ 223≤n := by
  obtain ⟨v,_,h,_⟩ := flight.2.2.2.2.2
  have c : Clock 367 104 edited.toState := ⟨v,h⟩
  have pin : Pinned (Clock 367 104) := Separates.pinned (Clock.separates (by decide))
  rw [detailed pin paid.distinct,and_iff_right c]
  exact (deadlines n).2

theorem fixed_pose (n : Nat) :
    Detailed (fun s => EqualReads s edited.toState) edited n ↔ 223≤n := by
  rw [detailed (stream _) paid.distinct,
    and_iff_right (show EqualReads edited.toState edited.toState from fun _ => rfl)]
  exact (deadlines n).2

theorem exact_lengths (n : Nat) :
    Strata.price (Strata.trace edited) n=5 ↔
      ∀ g : FiniteState, Box g → Fuse.Same g.toState edited.toState n →
        g.toState=edited.toState :=
  (threshold n).trans (known_box n).symm

#print axioms fixed_count
#print axioms anchored
#print axioms fixed_pose
#print axioms exact_lengths
end LangtonsAnt.Pigment.Dinghy
