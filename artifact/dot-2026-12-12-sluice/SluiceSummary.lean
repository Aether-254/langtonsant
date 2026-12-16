import SluiceLink

/-!
# Histogram release or the all-high-record obstruction

These tests are sufficient for the actual edits. There is no
converse from failure of both local tests to global nonexistence.
-/
namespace LangtonsAnt.Pigment.Sluice
open Palette Inlet
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {N R t : Nat}

def Frequent (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Open (profile s t r o)

theorem release (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+3<Bight.level r o) (h : Open (profile f.toState t r o))
    (n : N+2≤t) (a : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 ∨
      Dock.Extension f (Bight.add f r (Sill.pivot r o)) N R 2 :=
  Sill.options z (by omega) ((open_iff z b).mp h) n a

theorem local_blocked (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+3<Bight.level r o)
    (h : ¬Open (profile f.toState t r o)) : Blocked (profile f.toState t r o) := by
  obtain ⟨n,rfl,v⟩ := fresh z b
  rw [normalized] at h ⊢
  exact v.blocked h

theorem cofinal : Frequent f.toState ↔ Sill.Frequent f.toState := by
  constructor
  · intro h K
    obtain ⟨t,r,o,b,z,w⟩ := h (K+2*radius f+3)
    exact ⟨t,r,o,by omega,z,(open_iff z (by omega)).mp w⟩
  intro h K
  obtain ⟨t,r,o,b,z,w⟩ := h (K+2*radius f+3)
  exact ⟨t,r,o,by omega,z,(open_iff z (by omega)).mpr w⟩

theorem Frequent.direct (h : Frequent f.toState) : Quay.Direct f 2 :=
  (cofinal.mp h).direct

theorem failure (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      Blocked (profile f.toState t r o) := by
  have v : ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      ¬Open (profile f.toState t r o) := by
    apply Classical.byContradiction
    intro b
    apply a
    apply Frequent.direct
    intro K
    apply Classical.byContradiction
    intro c
    exact b ⟨K,fun t r o l z w => c ⟨t,r,o,l,z,w⟩⟩
  obtain ⟨k,u⟩ := v
  exact ⟨k+2*radius f+3,fun t r o h z => local_blocked z (by omega) (u t r o (by omega) z)⟩

#print axioms release
#print axioms local_blocked
#print axioms cofinal
#print axioms Frequent.direct
#print axioms failure
end LangtonsAnt.Pigment.Sluice
