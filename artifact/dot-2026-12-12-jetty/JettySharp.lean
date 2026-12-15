import JettyBound
import KeelBoot

/-!
# Minimum initial ink to remain in the incoming half-plane

The time horizon counts observed positions: Ahead s m uses indices
0,...,m-1, not the endpoint m. The infinite minimum is attained by a
delayed standard highway; the lower bound does not assume a highway.
-/
namespace LangtonsAnt.Pigment.Jetty
open Dock
set_option maxHeartbeats 750000

def price (m : Nat) :=
  if m≤2 then 0 else if m≤38 then 1 else if m≤106 then 2 else
  if m≤918 then 3 else 4

theorem shield : Protected Keel.starter.toState :=
  Keel.usable.closed

theorem prices (c m : Nat) : price m≤c ↔
    (c=0 → m≤2) ∧ (c=1 → m≤38) ∧ (c=2 → m≤106) ∧ (c=3 → m≤918) := by
  unfold price
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem horizon (c m : Nat) :
    (∃ f : FiniteState, f.black.length≤c ∧ Ahead f.toState m) ↔ price m≤c := by
  rw [prices]
  by_cases p : 4≤c
  · exact ⟨fun _ => by omega,fun _ => ⟨Keel.starter,p,permanent shield m⟩⟩
  have a : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · rw [zero.criterion];omega
  · rw [one.criterion];omega
  · rw [two.criterion];omega
  rw [last.criterion];omega

theorem unlimited (c : Nat) :
    (∃ f : FiniteState, f.black.length≤c ∧ Protected f.toState) ↔ 4≤c := by
  constructor
  · rintro ⟨f,l,h⟩
    exact Nat.le_trans (finite h) l
  exact fun l => ⟨Keel.starter,l,shield⟩

theorem highway (c : Nat) :
    (∃ f : FiniteState, f.black.length≤c ∧ Protected f.toState ∧
      EventuallyStandard f.toState) ↔ 4≤c := by
  constructor
  · rintro ⟨f,l,h,_⟩
    exact Nat.le_trans (finite h) l
  exact fun l => ⟨Keel.starter,l,shield,Keel.usable.standard⟩

#print axioms shield
#print axioms horizon
#print axioms unlimited
#print axioms highway
end LangtonsAnt.Pigment.Jetty
