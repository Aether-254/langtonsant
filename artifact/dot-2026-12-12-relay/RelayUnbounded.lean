import RelayOptimal

/-!
# Even the standard promise gives no certifiable stopping time

On the blank stream, at every finite cut there is a continuation
of the same exact positive initial count, eventually standard too,
but with no translating clock of any positive period by an
arbitrarily prescribed deadline.
-/
namespace LangtonsAnt.Pigment.Relay
open Tiles Ledger Guide
set_option maxHeartbeats 0
variable {C : Nat}

theorem unavailable (l : 0<C) :
    ∃ f : FiniteState, Input C f ∧ EqualReads f.toState blank ∧
      ∀ K J : Nat, ∃ g : FiniteState, Input C g ∧ tape g.toState K=tape f.toState K ∧
        ∀ T≤J, ∀ P, 0<P → ¬Clock T P g.toState := by
  let f := padded [] C
  have e : EqualReads f.toState blank := by
    have z : (initial []).toState=blank := by
      simp [initial,pad,cells,FiniteState.toState,blank]
    rw [←z]
    exact invisible _ _
  refine ⟨f,witness (Nat.zero_le _),e,?_⟩
  intro K J
  let k := K+J+12080+104
  let ys := delayAfter [] k
  let g := padded ys C
  have mass : ys.count true≤C := by
    unfold ys; rw [cost];exact l
  have q := witness mass
  refine ⟨g,q,tape_eq.mpr (shorten (quiet [] k C) (by unfold k;omega)),?_⟩
  intro T b P h
  rintro ⟨v,u⟩
  obtain ⟨_,_,_,_,_,w,_,standardTail⟩ := q
  have earlier : Clock T 104 g.toState :=
    ⟨w,Oblique.Clock.pull u h standardTail.1⟩
  have old : Clock (J+12080) 104 f.toState :=
    Clock.invariant _ _ e.symm ⟨(-2,-2),fun n hn => blank_highway n (by omega)⟩
  have later := later_padded (k:=k) (by unfold k;omega) old earlier
  omega

#print axioms unavailable
end LangtonsAnt.Pigment.Relay
