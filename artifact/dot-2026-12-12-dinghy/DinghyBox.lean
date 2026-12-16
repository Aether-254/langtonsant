import DinghyArrival
import DinghyShield

/-!
# Indistinguishable until read 222 despite tight side information

The spare mark is invisible on the entire edited trajectory.
Swapping it in for (2,6) leaves the first 222 observations
unchanged and causes a mismatch at the next one. No claim about
the spare trajectory's long-term behavior is used.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Palette Ledger
set_option maxHeartbeats 840000

theorem missed : ∀ i, (run edited.toState i).pos≠(-1,6) := by
  have a := shadow (p:=(-6,5)) sample.high sample.need (by decide) (by decide)
  rw [show Buoy.place .north target (-6,5)=(-1,6) by decide] at a
  exact a

theorem swap :
    Match edited spare 222 ∧ readColor edited.toState 222=true ∧
      readColor spare.toState 222=false := by
  refine switch (p:=(2,6)) (q:=(-1,6)) rfl rfl flight.2.2.2.2.1
    (fun i _ => missed i) ?_ (by decide) (by decide)
  intro a h u
  change a∈middle.black++[(-1,6)] ↔ a∈middle.black++[(2,6)]
  simp [h,u]

theorem clash (a : EqualReads spare.toState edited.toState) : False := by
  have u := a 222
  rw [swap.2.1,swap.2.2] at u
  contradiction

/-- The extrema here are of the union of the head and the initial
ink, not the ink-only set. The start itself attains x=-1. -/
def Box (g : FiniteState) :=
  g.pos=(-1,1) ∧ g.dir=.west ∧ g.black.Nodup ∧ g.black.length=5 ∧ radius g=6 ∧
  (∀ p∈g.black, -1≤p.1 ∧ p.1≤5 ∧ -1≤p.2 ∧ p.2≤6) ∧
  (5,3)∈g.black ∧ (1,-1)∈g.black ∧ (∃ p∈g.black, p.2=6)

theorem same_box : Box edited ∧ Box spare := by
  let valid := fun p : Point => decide (-1≤p.1 ∧ p.1≤5 ∧ -1≤p.2 ∧ p.2≤6)
  have x : edited.black.all valid=true := by decide
  have y : spare.black.all valid=true := by decide
  constructor
  · exact ⟨rfl,rfl,by decide,rfl,by decide,
      fun p l => of_decide_eq_true (List.all_eq_true.mp x p l),
      by decide,by decide,⟨(2,6),by decide,rfl⟩⟩
  exact ⟨rfl,rfl,by decide,rfl,by decide,
    fun p l => of_decide_eq_true (List.all_eq_true.mp y p l),
    by decide,by decide,⟨(-1,6),by decide,rfl⟩⟩

theorem recover (n : Nat) :
    (∀ g : FiniteState, g.black.length≤5 → Fuse.Same g.toState edited.toState n →
      EqualReads g.toState edited.toState) ↔ 223≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    exact clash (h spare (by decide) (shorten swap.1.reads (by omega)))
  intro k g b q
  exact ((deadlines n).2.mpr k).forecast paid.distinct b q

theorem known_box (n : Nat) :
    (∀ g : FiniteState, Box g → Fuse.Same g.toState edited.toState n →
      g.toState=edited.toState) ↔ 223≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    have u := h spare same_box.2 (shorten swap.1.reads (by omega))
    exact clash (by rw [u];exact fun _ => rfl)
  intro k g b q
  exact ((deadlines n).2.mpr k).fixed paid.distinct
    (Nat.le_of_eq b.2.2.2.1) b.1 b.2.1 q

theorem binary (n : Nat) :
    (∀ g : FiniteState, g=edited ∨ g=spare → Fuse.Same g.toState edited.toState n →
      g=edited) ↔ 223≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    have u := h spare (.inr rfl) (shorten swap.1.reads (by omega))
    exact clash (by rw [u];exact fun _ => rfl)
  intro k g b q
  rcases b with e|rfl
  · exact e
  exact (clash ((recover n).mpr k spare (by decide) q)).elim

#print axioms missed
#print axioms swap
#print axioms clash
#print axioms same_box
#print axioms recover
#print axioms known_box
#print axioms binary
end LangtonsAnt.Pigment.Dinghy
