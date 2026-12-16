import HarborChain

/-!
# Exact support line contacts and protected tail

The finite transient returns to height zero at indices 6, 92
and 100. From the latch onward the lower bound is 18.
-/
namespace LangtonsAnt.Pigment.Harbor
open Sill (On)
open Fourteen
set_option maxHeartbeats 840000
variable {f : FiniteState} {k : Nat} {p : Point}

theorem Latch.shelter (q : Latch f) (j : Nat) : 18≤weight (run f.toState j).pos := by
  have h := (Keel.entered q.2.2).1
  have u := seed_stays h.heading h.matches j
  rw [rotate_run] at u
  have l := u.1
  have c := Keel.ceiling (X:=f.pos.2) (Y:= -f.pos.1) u
  change f.pos.2≤(run f.toState j).pos.2 at l
  change -(run f.toState j).pos.1≤ -f.pos.1+3 at c
  rw [q.1] at l c
  unfold weight;omega

theorem Probe.anchor (h : Probe) :
    (run starter.toState 993).pos=(12,9) ∧ (run starter.toState 993).dir=.north ∧
    Fuse.Signal (run starter.toState 993) 0 := by
  obtain ⟨g,a,v⟩ := h
  rw [a.out]
  refine ⟨v.1,v.2.1,?_⟩
  intro j
  have e := (Keel.entered v.2.2).1.reads j
  rw [rotate_readColor] at e
  exact e.trans (congrArg Seal.hue (Nat.zero_add j).symm)

theorem Probe.safe (h : Probe) (k : Nat) :
    Guard k (run starter.toState k).pos := by
  obtain ⟨g,a,v⟩ := h
  by_cases b : k<993
  · simpa only [Nat.zero_add] using a.through k b
  obtain ⟨i,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt b)
  rw [run_add,a.out]
  have y := v.shelter i
  refine ⟨?_,fun b => by omega,fun b => by omega,fun b => by omega,fun b => by omega⟩
  unfold Row
  split
  · omega
  split
  · omega
  split <;> omega

theorem Row.dates (a : Row k p) :
    weight p=0 ↔ k=0 ∨ k=6 ∨ k=92 ∨ k=100 := by
  unfold Row at a
  split at a
  · rw [a];exact iff_of_true rfl (by omega)
  split at a
  · rw [a];exact iff_of_true rfl (by omega)
  split at a
  · rw [a];exact iff_of_true rfl (by omega)
  omega

theorem Row.region (a : Row k p) :
    0<weight p ∨ p=(0,0) ∨ p=On 1 ∨ p=On (-2) := by
  unfold Row at a
  split at a
  · exact .inr (.inl a)
  split at a
  · exact .inr (.inr (.inl a))
  split at a
  · exact .inr (.inr (.inr a))
  exact .inl a

theorem Probe.rim (h : Probe) (k : Nat) :
    weight (run starter.toState k).pos=0 ↔ k=0 ∨ k=6 ∨ k=92 ∨ k=100 :=
  (h.safe k).1.dates

theorem Probe.touches (h : Probe) :
    (run starter.toState 6).pos=On 1 ∧ (run starter.toState 92).pos=On (-2) ∧
    (run starter.toState 100).pos=(0,0) :=
  ⟨(h.safe 6).1,(h.safe 92).1,(h.safe 100).1⟩

theorem Probe.marks (h : Probe) :
    (run starter.toState 3).pos=(1,0) ∧ (run starter.toState 36).pos=(2,4) ∧
    (∀ i<3, (run starter.toState i).pos≠(1,0)) ∧
    (∀ i<36, (run starter.toState i).pos≠(2,4)) :=
  ⟨(h.safe 3).2.2.1 rfl,(h.safe 36).2.2.2.2 rfl,
    fun i => (h.safe i).2.1,fun i => (h.safe i).2.2.2.1⟩

#print axioms Latch.shelter
#print axioms Probe.anchor
#print axioms Probe.safe
#print axioms Row.dates
#print axioms Row.region
#print axioms Probe.rim
#print axioms Probe.touches
#print axioms Probe.marks
end LangtonsAnt.Pigment.Harbor
