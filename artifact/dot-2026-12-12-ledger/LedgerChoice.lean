import LedgerJudge

/-!
# Reconstructing the future and deciding a family of clocks

A positive finite certificate, in the sense of excluding all negative
realizations, is possible exactly when the observed black first visits
exhaust the cap. A negative start for a bounded clock family always
has a finite obstruction, even without a cap. There is no promised
uniform bound on the size of this negative obstruction.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {s : State} {n C T B P : Nat}

theorem stream (s : State) : Pinned (fun t => EqualReads t s) := by
  apply Separates.pinned (n:=0)
  intro t u _ a b k
  exact (a k).trans (b k).symm

theorem respects (s : State) : Invariant (fun t => EqualReads t s) := by
  intro t u e a k
  exact (e k).symm.trans (a k)

theorem future (d : f.black.Nodup) (u : f.black.length≤C) :
    Safe (fun t => EqualReads t f.toState) f C n ↔ Exhausted f C n := by
  rw [safe (stream _) (respects _) d u]
  exact and_iff_right (fun _ => rfl)

theorem reconstruct (d : f.black.Nodup) :
    Detailed (fun t => t=f.toState) f n ↔ Covered f n := by
  have pin : Pinned (fun t => t=f.toState) :=
    (stream f.toState).sub (fun _ h _ => by rw [h])
  rw [detailed pin d]
  exact and_iff_right rfl

theorem clock (p : 0<P) (d : f.black.Nodup) (u : f.black.length≤C) :
    (Safe (Clock T P) f C n ↔ Clock T P f.toState ∧ Exhausted f C n) ∧
    (Detailed (Clock T P) f n ↔ Clock T P f.toState ∧ Covered f n) := by
  have pin : Pinned (Clock T P) := Separates.pinned (Clock.separates p)
  exact ⟨safe pin (Clock.invariant T P) d u,detailed pin d⟩

theorem family (d : f.black.Nodup) (u : f.black.length≤C) :
    (Safe (By T B) f C n ↔ By T B f.toState ∧ Exhausted f C n) ∧
    (Detailed (By T B) f n ↔ By T B f.toState ∧ Covered f n) :=
  ⟨safe (By.pinned _ _) (By.invariant _ _) d u,detailed (By.pinned _ _) d⟩

theorem negative (a : ¬By T B s) : ∃ n, ∀ t : State, Same t s n → ¬By T B t :=
  (By.pinned T B).reject (By.invariant T B) a

theorem clock_negative (p : 0<P) (a : ¬Clock T P s) :
    ∃ n, ∀ t : State, Same t s n → ¬Clock T P t :=
  (Separates.pinned (Clock.separates p)).reject (Clock.invariant T P) a

theorem no_cap (s : FiniteState) (d : s.black.Nodup) (T B n : Nat) :
    ∃ g : FiniteState, g.black.length=s.black.length+1 ∧ g.black.Nodup ∧
      Match s g n ∧ ¬By T B g.toState := by
  obtain ⟨_,_,g,h,u,w,_,neg⟩ := insert (By.pinned T B) d n
  exact ⟨g,by rw [h,List.length_cons],u,w,neg⟩

#print axioms future
#print axioms reconstruct
#print axioms clock
#print axioms family
#print axioms negative
#print axioms clock_negative
#print axioms no_cap
end LangtonsAnt.Pigment.Ledger
