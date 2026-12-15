import EchoAlternatives
import LedgerClose

/-!
# Complete three-way semantics for a finite tape

Yes and no are universal over all realizations. Unknown gives two
concrete opposite realizations, each with exactly C marks and even
the same starting pose as the hidden start. For positive inputs an
unknown answer persists forever exactly when some allowed mark
is never consumed by the actual initial black first visits.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {C n : Nat} {f : FiniteState} {Q : State → Prop} {result : Option Bool}

def verdict (sure possible : Bool) : Option Bool :=
  if sure then some true else if possible then none else some false

structure Ruling (Q : State → Prop) (f : FiniteState) (C n : Nat) (result : Option Bool) : Prop where
  yes : result=some true ↔ Safe Q f C n
  no : result=some false ↔ ¬Possible Q C (tape f.toState n)
  open_case : result=none ↔ Clash Q f C n

theorem observed (d : f.black.Nodup) (u : f.black.length≤C) (a : Q f.toState) :
    Possible Q C (tape f.toState n) :=
  on_tape.mpr ⟨f,d,u,fun _ _ => rfl,a⟩

theorem ruling (pin : Pinned Q) (inv : Invariant Q) (event : Event Q)
    (d : f.black.Nodup) (u : f.black.length≤C)
    {yes maybe : Bool} (y : yes=true ↔ Safe Q f C n)
    (m : maybe=true ↔ Possible Q C (tape f.toState n)) :
    Ruling Q f C n (verdict yes maybe) := by
  have both (a : yes=true) : maybe=true :=
    m.mpr (observed d u ((y.mp a) f d u (fun _ _ => rfl)))
  constructor
  · rw [←y];cases yes <;> cases maybe <;> decide
  · rw [←m];revert both;cases yes <;> cases maybe <;> decide
  rw [clash_iff pin inv event,←m,←y]
  cases yes <;> cases maybe <;> decide

def Complete (Q : State → Prop) (test : Nat → List Bool → Option Bool) :=
  ∀ (f : FiniteState) (C n : Nat), f.black.Nodup → f.black.length≤C →
    Ruling Q f C n (test C (tape f.toState n))

variable {test : Nat → List Bool → Option Bool}

theorem Complete.negative (z : Complete Q test) (pin : Pinned Q) (inv : Invariant Q)
    (d : f.black.Nodup) (u : f.black.length≤C) :
    (∃ N, ∀ n≥N, test C (tape f.toState n)=some false) ↔ ¬Q f.toState := by
  constructor
  · rintro ⟨N,h⟩ q
    exact ((z _ _ _ d u).no.mp (h N (Nat.le_refl _))) (observed d u q)
  intro h
  obtain ⟨N,l⟩ := no_later pin inv h C
  exact ⟨N,fun n a => (z _ _ _ d u).no.mpr (l n a)⟩

theorem Complete.positive (z : Complete Q test) (pin : Pinned Q) (inv : Invariant Q)
    (d : f.black.Nodup) (u : f.black.length≤C) :
    test C (tape f.toState n)=some true ↔ Q f.toState ∧ Exhausted f C n :=
  (z _ _ _ d u).yes.trans (safe pin inv d u)

theorem Complete.forever (z : Complete Q test) (pin : Pinned Q) (inv : Invariant Q)
    (event : Event Q) (d : f.black.Nodup) (u : f.black.length≤C) :
    (∀ n, test C (tape f.toState n)=none) ↔
      Q f.toState ∧ ¬(f.black.length=C ∧ AllUsed f) := by
  constructor
  · intro forever
    have q : Q f.toState := by
      apply Classical.byContradiction
      intro neg
      obtain ⟨N,a⟩ := (z.negative pin inv d u).mpr neg
      have eq := a N (Nat.le_refl _)
      rw [forever] at eq
      contradiction
    refine ⟨q,?_⟩
    rintro ⟨e,a⟩
    obtain ⟨_,_,p,v,h⟩ := event f q
    have eq := (z.positive pin inv d u).mpr ⟨q,e,a.close h p⟩
    rw [forever] at eq
    contradiction
  rintro ⟨q,b⟩ n
  apply (z _ _ _ d u).open_case.mpr
  rw [clash_iff pin inv event,safe pin inv d u]
  exact ⟨observed d u q,fun h => b ⟨h.2.1,h.2.2.all⟩⟩

#print axioms ruling
#print axioms Complete.negative
#print axioms Complete.positive
#print axioms Complete.forever
end LangtonsAnt.Pigment.Echo
