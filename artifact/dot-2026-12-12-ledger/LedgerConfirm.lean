import LedgerChoice
import LedgerModel

/-!
# Turning a concrete finite-state checker into an exact prefix test

No location, heading or radius is passed to confirm. It answers
whether *every* realization within the cap is positive. Its negative
answer does not say that the hidden realization is negative.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {Q : State → Prop} {f g : FiniteState} {n C : Nat}

def confirm (check : FiniteState → Bool) (C : Nat) (xs : List Bool) : Bool :=
  let m := model xs
  decide (m.black.length=C) && check m

theorem Safe.same (w : Same g.toState f.toState n) : Safe Q g C n ↔ Safe Q f C n := by
  constructor
  · intro h a d u z
    exact h a d u (fun k l => (z k l).trans (w k l).symm)
  intro h a d u z
  exact h a d u (fun k l => (z k l).trans (w k l))

theorem confirms (pin : Pinned Q) (inv : Invariant Q)
    {check : FiniteState → Bool} (test : ∀ g : FiniteState, check g=true ↔ Q g.toState)
    (u : f.black.length≤C) :
    confirm check C (tape f.toState n)=true ↔ Safe Q f C n := by
  let m := model (tape f.toState n)
  obtain ⟨w,l,h⟩ := least f n
  rw [←Safe.same w,safe pin inv (distinct _) (Nat.le_trans l u)]
  change (decide (m.black.length=C) && check m) = true ↔ Q m.toState ∧ m.black.length=C ∧ Covered m n
  rw [Bool.and_eq_true,decide_eq_true_eq,test,and_iff_left h,and_comm]

theorem exhausted (d : f.black.Nodup) (u : f.black.length≤C) :
    (model (tape f.toState n)).black.length=C ↔ Exhausted f C n := by
  let m := model (tape f.toState n)
  obtain ⟨w,l,h⟩ := least f n
  constructor
  · intro e
    have eq := h.forecast (distinct _) (g:=f) (by omega) (fun k a => (w k a).symm)
    have a : Safe (fun t => EqualReads t m.toState) m C n :=
      (future (distinct _) (by omega)).mpr ⟨e,h⟩
    apply (future d u).mp
    intro g nd x b k
    exact (a g nd x (fun i v => (b i v).trans (w i v).symm) k).trans (eq k).symm
  rintro ⟨e,c⟩
  have z : m.black.length≤C := Nat.le_trans l u
  have q : Safe (fun t => EqualReads t f.toState) m C n :=
    (Safe.same w).mpr ((future d u).mpr ⟨e,c⟩)
  exact ((safe (stream _) (respects _) (distinct _) z).mp q).2.1

#print axioms confirms
#print axioms exhausted
end LangtonsAnt.Pigment.Ledger
