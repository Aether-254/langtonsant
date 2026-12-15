import EchoVerdict

/-!
# Every genuine sample has exactly one limiting behavior

With a cap that is only known as an upper bound, slack alone prevents
positive finite detection. With the exact count given as the cap, only
unvisited initial ink remains as a possible obstruction on a positive.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {C n : Nat} {f : FiniteState} {Q : State → Prop}
  {test : Nat → List Bool → Option Bool}

structure Limit (Q : State → Prop) (test : Nat → List Bool → Option Bool)
    (f : FiniteState) (C : Nat) : Prop where
  affirmative : ∀ n, test C (tape f.toState n)=some true ↔ Q f.toState ∧ Exhausted f C n
  settles : (∃ N, ∀ n≥N, test C (tape f.toState n)=some true) ↔
    Q f.toState ∧ f.black.length=C ∧ AllUsed f
  negative : (∃ N, ∀ n≥N, test C (tape f.toState n)=some false) ↔ ¬Q f.toState
  permanent : (∀ n, test C (tape f.toState n)=none) ↔
    Q f.toState ∧ ¬(f.black.length=C ∧ AllUsed f)

theorem Complete.limit (z : Complete Q test) (pin : Pinned Q) (inv : Invariant Q)
    (event : Event Q) (d : f.black.Nodup) (u : f.black.length≤C) :
    Limit Q test f C := by
  refine ⟨fun _ => z.positive pin inv d u,?_,z.negative pin inv d u,z.forever pin inv event d u⟩
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨q,e,a⟩ := (z.positive pin inv d u).mp (h N (Nat.le_refl _))
    exact ⟨q,e,a.all⟩
  rintro ⟨q,e,a⟩
  obtain ⟨_,_,p,v,h⟩ := event f q
  exact ⟨_,fun n l => (z.positive pin inv d u).mpr ⟨q,e,(a.close h p).mono l⟩⟩

theorem Limit.exact (z : Limit Q test f f.black.length) :
    (∀ n, test f.black.length (tape f.toState n)=none) ↔ Q f.toState ∧
    ∃ x∈f.black, ∀ k, (run f.toState k).pos≠x := by
  rw [z.permanent,and_iff_right rfl]
  apply and_congr_right
  intro _
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    intro p u
    apply Classical.byContradiction
    exact fun h => no ⟨p,u,fun k e => h ⟨k,e⟩⟩
  rintro ⟨p,u,h⟩ a
  obtain ⟨k,e⟩ := a p u
  exact h k e

theorem Complete.monotone (z : Complete Q test) (d : f.black.Nodup) (u : f.black.length≤C)
    {m : Nat} {b : Bool} (v : test C (tape f.toState n)=some b) (a : n≤m) :
    test C (tape f.toState m)=some b := by
  cases b with
  | false => exact (z _ _ _ d u).no.mpr (fun h => (z _ _ _ d u).no.mp v (smaller h a))
  | true =>
    have w := (z _ _ _ d u).yes.mp v
    exact (z _ _ _ d u).yes.mpr (fun g r l s => w g r l (shorten s a))

#print axioms Complete.limit
#print axioms Limit.exact
#print axioms Complete.monotone
end LangtonsAnt.Pigment.Echo
