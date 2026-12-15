import RelayPad

/-!
# A delayed extra bit forces a strictly later onset

Complete visibility of the coded markers forces eventual tape
divergence. Translating tapes with a common clock starting by t
are separated by t+104 outputs. Thus an extension agreeing that
long and carrying a different mark count cannot have that clock.
-/
namespace LangtonsAnt.Pigment.Relay
open Tiles Ledger Fuse
set_option maxHeartbeats 0
variable {xs ys : List Bool} {k t u C : Nat}

theorem separates (l : xs.count true<ys.count true) :
    ¬EqualReads (initial ys).toState (initial xs).toState := by
  intro e
  have sub : (initial ys).black ⊆ (initial xs).black := by
    intro p m
    let n := exposed ys.length (ys.count true)
    obtain ⟨j,b,q⟩ := covered checked (Nat.le_refl n) p m
    have a := (cylinder (s:=(initial xs).toState) (t:=(initial ys).toState) (n:=n) rfl rfl).mp
      (fun i _ => (e i).symm) j b
    rw [q] at a
    exact of_decide_eq_true (a.trans (decide_eq_true m))
  have q := (markers ys).1.length_le_of_subset sub
  rw [(markers ys).2,(markers xs).2] at q
  omega

theorem later (l : t+104≤k)
    (a : Clock t 104 (initial xs).toState)
    (b : Clock u 104 (initial (delayAfter xs k)).toState) : t<u := by
  apply Nat.lt_of_not_le
  intro bad
  obtain ⟨v,w⟩ := b
  have r : Clock t 104 (initial (delayAfter xs k)).toState :=
    ⟨v,fun j h => w j (Nat.le_trans bad h)⟩
  have e := Clock.separates (T:=t) (show 0<104 from by decide)
    (shorten (agrees xs k) l) r a
  exact separates (by rw [cost];omega : xs.count true<(delayAfter xs k).count true) e

theorem quiet (xs : List Bool) (k C : Nat) :
    Same (padded (delayAfter xs k) C).toState (padded xs C).toState k := by
  intro j l
  rw [invisible,invisible]
  exact agrees xs k j l

theorem later_padded (l : t+104≤k)
    (a : Clock t 104 (padded xs C).toState)
    (b : Clock u 104 (padded (delayAfter xs k) C).toState) : t<u :=
  later l (Clock.invariant _ _ (invisible xs C) a)
    (Clock.invariant _ _ (invisible _ _) b)

#print axioms separates
#print axioms later
#print axioms quiet
#print axioms later_padded
end LangtonsAnt.Pigment.Relay
