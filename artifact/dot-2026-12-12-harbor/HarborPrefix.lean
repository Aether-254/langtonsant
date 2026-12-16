import HarborRecord

/-!
# Prefix-by-prefix comparison

The two tests become relevant at read 6 and read 92 of the
pivot template, respectively, so observing n reads tests the
first exactly for n>6 and the second exactly for n>92.
-/
namespace LangtonsAnt.Pigment.Harbor
open Sill (Hinge On)
open Bight (view)
open Palette
set_option maxHeartbeats 820000
variable {f : FiniteState} {r : Direction} {o p : Point} {T k : Nat}

theorem Row.stage (a : Row k p) :
    0<weight p ∨ p=(0,0) ∨ (k=6 ∧ p=On 1) ∨ (k=92 ∧ p=On (-2)) := by
  unfold Row at a
  split at a
  · exact .inr (.inl a)
  split at a
  · exact .inr (.inr (.inl ⟨by omega,a⟩))
  split at a
  · exact .inr (.inr (.inr ⟨by omega,a⟩))
  exact .inl a

theorem Probe.prefix_iff (a : Probe) (z : Hinge f T r o)
    (b : 2*(radius f:Int)<Bight.level r o) (n : Nat) :
    Fuse.Same (view r o (add f r o).toState T) starter.toState n ↔
      (6<n → (view r o f.toState T).board (On 1)=false) ∧
      (92<n → (view r o f.toState T).board (On (-2))=false) := by
  rw [Fuse.cylinder (s:=view r o (add f r o).toState T)
    (t:=starter.toState) (copied z).1 (copied z).2]
  constructor
  · intro q
    constructor
    · intro h
      have x := q 6 h
      rw [a.touches.1,line z] at x
      exact x
    intro h
    have y := q 92 h
    rw [a.touches.2.1,line z] at y
    exact y
  rintro ⟨x,y⟩ j l
  rcases (a.safe j).1.stage with u|u|⟨rfl,u⟩|⟨rfl,u⟩
  · exact front z b u
  · rw [u,show (0,0)=On 0 by rfl,line z]
    exact z.pivot
  · rw [u,line z]
    exact x l
  rw [u,line z]
  exact y l

theorem Probe.dates (a : Probe) (z : Inlet.Record f.toState T r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) (n : Nat) :
    Fuse.Same (view r (Sill.pivot r o) (edited f r o).toState (T-2)) starter.toState n ↔
      (6<n → ¬∃ i, i+2<T ∧ (run f.toState i).pos=Buoy.place r o (0,-2)) ∧
      (92<n → ¬∃ i, i+2<T ∧ (run f.toState i).pos=Buoy.place r o (-3,1)) := by
  rw [edited,a.prefix_iff (Sill.prior z b) (by rw [Sill.pivot_height];omega)]
  have x := Bool.eq_false_iff.trans (not_congr (Sill.stamped z b 1))
  have y := Bool.eq_false_iff.trans (not_congr (Sill.stamped z b (-2)))
  rw [x,y]
  rfl

#print axioms Row.stage
#print axioms Probe.prefix_iff
#print axioms Probe.dates
end LangtonsAnt.Pigment.Harbor
