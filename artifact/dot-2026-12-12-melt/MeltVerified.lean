import MeltCost
import MeltSample
import LumenVerified

/-!
# An actual nine-to-ten board pair

Times are zero-based. The old and edited tapes first differ at read
147. At budget ten this gives an exact identification threshold of
148 reads for the edited tape, without a supplied pose.
-/
namespace LangtonsAnt.Pigment.Melt
open Lumen Ledger Strata
set_option maxHeartbeats 790000

theorem antecedent :
    Palette.radius old=4 ∧ Bight.level .north target=12 ∧
    High old 147 .north target ∧ Inlet.Seen old.toState 147 .north target ∧
    Ready old 147 .north target ∧ Extras (Bight.view .north target old.toState 147).board :=
  ⟨sample.1,rfl,sample.high,sample.seen,sample.ready,
    ((reduce sample.record (by rw [sample.1];decide)).mp sample.ready).2⟩

theorem receipt :
    Echo (Lumen.Local old 147 .north target) ∧
    (run edited.toState 147).pos=target ∧
    (∀ i<147, (run edited.toState i).pos≠target) :=
  ⟨(same_iff sample.high).mpr sample.ready,first sample.high⟩

theorem difference :
    Fuse.Same edited.toState old.toState 147 ∧
    readColor old.toState 147=false ∧ readColor edited.toState 147=true :=
  ⟨sample.high.invisible.reads,sample.high.changed⟩

theorem coverage :
    Covered old 108 ∧ Covered edited 148 ∧ ¬Covered edited 147 :=
  ⟨sample.used,used sample.high (sample.used.mono (by decide))⟩

theorem cost :
    price (trace old) 147=9 ∧ price (trace edited) 147=9 ∧
    price (trace edited) 148=10 ∧ Minimal 9 (trace old) ∧ Minimal 10 (trace edited) :=
  prices sample.high sample.2.1 (sample.used.mono (by decide))

theorem identified (n : Nat) :
    (∀ g : FiniteState, g.black.length≤10 → Fuse.Same g.toState edited.toState n →
      EqualReads g.toState edited.toState) ↔ 148≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    have u := h old (by decide) (fun i b => (difference.1 i (by omega)).symm) 147
    rw [difference.2.1,difference.2.2] at u
    contradiction
  intro k g b q
  exact coverage.2.1.forecast (fresh sample.high sample.2.1) b (shorten q k)

theorem standard :
    (run edited.toState 394).pos=(13,6) ∧ (run edited.toState 394).dir=.north ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom edited.toState 394 104 v ∧
      StandardHighwayFrom edited.toState 496 v := by
  obtain ⟨p,d⟩ := land checked sample.high sample.ready
  have w := phase checked sample.high sample.ready
  have plain (u : Direction) : rotateDir .north u=u := by cases u <;> rfl
  rw [show inverseRotation .north=.north by rfl,plain] at d
  rw [show Buoy.place .north target (5,2)=(13,6) by rfl] at p
  rw [show 147+247=394 by rfl] at p d w
  rw [show 147+349=496 by rfl] at w
  unfold edited
  exact ⟨p,d,w⟩

#print axioms antecedent
#print axioms receipt
#print axioms difference
#print axioms coverage
#print axioms cost
#print axioms identified
#print axioms standard
end LangtonsAnt.Pigment.Melt
