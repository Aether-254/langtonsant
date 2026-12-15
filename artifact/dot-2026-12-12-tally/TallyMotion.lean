import TallyBlind

/-!
# Sharp joint complexity for motion observations alone

Unknown initial heading causes exactly the Parallax impossibility
region. In the remaining region the same deadline works as for a
fully equipped observer. Revealing just the initial count cannot
improve either statement.
-/
namespace LangtonsAnt.Pigment.Tally
open Meter Fuse SpanRay Compass
set_option maxHeartbeats 0
variable {R C n : Nat} {f : FiniteState} {P : State → Prop}

theorem positions_test (d : Evidence) (ok : Parallax.possible R C)
    (box : Bounded f.toState R) (nd : f.black.Nodup) (u : f.black.length≤C) (l : toll R C≤n) :
    positions R C n (steps f.toState n)=true ↔ Immediate f.toState := by
  unfold positions
  split
  · rename_i h
    rw [loop_spec d box u l]
    apply and_iff_left_of_imp
    intro a
    have r := Pocket.minimum Pocket.capacities box a
    have c : 11≤C := by
      obtain ⟨i,w⟩ := a
      exact Nat.le_trans (cardinal i).1 (Nat.le_trans w.lower u)
    rcases h with x|y|z
    · have r3 : R=3 := by omega
      subst R
      have time : 76<n := by
        by_cases m : C=11
        · subst C;rw [eleven r,ite_eq_left (Nat.le_refl _)] at l;omega
        have t := baseline r (by omega : 12≤C)
        omega
      obtain ⟨k,v,b,e⟩ := comes_back Pocket.capacities short_returns box a
      exact ⟨k,v,by omega,e⟩
    · omega
    exact Parallax.seen_iff.mp z
  rename_i h
  have r : 4≤R := by omega
  have c : 11≤C := by omega
  have time : 92<n := by
    by_cases m : C=11
    · subst C;rw [eleven (by omega),ite_eq_right (by omega)] at l;omega
    have t := roomy r (by omega : 12≤C)
    omega
  exact guess d box nd u l time (fun b => h (Or.inr (Or.inr (Parallax.seen_iff.mpr b))))
    (Or.resolve_left ok (by omega))

def CountMotion (P : State → Prop) (R C n : Nat) :=
  Judge P R C (fun f => (f.black.length,steps f.toState n))

theorem equipped (h : CountMotion P R C n) : Rich P R C n := by
  obtain ⟨a,b⟩ := h
  exact ⟨fun x => a (x.1,x.2.2.2.2),b⟩

theorem stream (h : CountMotion P R C n) : Parallax.Full P R C := by
  obtain ⟨a,b⟩ := h
  exact ⟨fun c xs => a (c,(List.range (n+1)).map xs),b⟩

theorem complete_motion (d : Evidence)
    (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    (Parallax.Motion P R C n ↔ Parallax.possible R C ∧ toll R C≤n) ∧
    (CountMotion P R C n ↔ Parallax.possible R C ∧ toll R C≤n) := by
  have up (h : Parallax.possible R C ∧ toll R C≤n) : Parallax.Motion P R C n :=
    ⟨positions R C n,fun f nd u b => (positions_test d h.1 b nd u h.2).trans (eq f).symm⟩
  have extra : Parallax.Motion P R C n → CountMotion P R C n := by
    rintro ⟨p,q⟩
    exact ⟨fun x => p x.2,q⟩
  have down (h : CountMotion P R C n) : Parallax.possible R C ∧ toll R C≤n :=
    ⟨Parallax.necessary Parallax.witnesses eq (stream h),lower d eq (equipped h)⟩
  exact ⟨⟨fun h => down (extra h),up⟩,⟨down,fun h => extra (up h)⟩⟩

#print axioms positions_test
#print axioms complete_motion
end LangtonsAnt.Pigment.Tally
