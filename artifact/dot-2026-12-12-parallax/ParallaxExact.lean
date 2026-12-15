import ParallaxTest

/-!
# The count/radius dichotomy

The possible pairs admit a bounded observation, using positions
alone. For all other pairs there are equal-count witnesses with the
same entire infinite trace, so even an unbounded test with the two
extra pieces of information (exact count and all later positions)
cannot succeed.
-/
namespace LangtonsAnt.Pigment.Parallax
open Compass Meter Fuse SpanRay
set_option maxHeartbeats 0
variable {P : State → Prop} {R C n : Nat}

def Motion (P : State → Prop) (R C n : Nat) : Prop :=
  ∃ classifier : List Point → Bool, ∀ f : FiniteState, f.black.Nodup →
    f.black.length≤C → Bounded f.toState R →
      (classifier (steps f.toState n)=true ↔ P f.toState)

def Full (P : State → Prop) (R C : Nat) : Prop :=
  ∃ classifier : Nat → (Nat → Point) → Bool, ∀ f : FiniteState, f.black.Nodup →
    f.black.length≤C → Bounded f.toState R →
      (classifier f.black.length (fun k => (run f.toState k).pos)=true ↔ P f.toState)

theorem detailed (h : Motion P R C n) : Full P R C := by
  obtain ⟨a,b⟩ := h
  exact ⟨fun _ xs => a ((List.range (n+1)).map xs),b⟩

theorem edge_pair (d : Examples) (big : 4≤R) :
    ∃ f g, Doubles R (critical R) f g := by
  obtain ⟨a,b,c,x,y,z⟩ := d
  by_cases e : R≤4
  · rw [critical,ite_eq_left e]
    exact equal_paths four big
  by_cases u : R=5
  · rw [critical,ite_eq_right e,ite_eq_left u,←c]
    exact doubles a ((Pocket.fits_iff Pocket.capacities).mpr (by omega)) (by omega)
  rw [critical,ite_eq_right e,ite_eq_right u,←z]
  exact doubles x ((Pocket.fits_iff Pocket.capacities).mpr (by omega)) (by omega)

theorem necessary (d : Examples) (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState)
    (h : Full P R C) : possible R C := by
  obtain ⟨p,ok⟩ := h
  by_cases s : R≤3
  · exact Or.inl s
  by_cases t : C<critical R
  · exact Or.inr t
  obtain ⟨f,g,w⟩ := edge_pair d (by omega : 4≤R)
  have e : (fun k => (run f.toState k).pos)=(fun k => (run g.toState k).pos) := funext w.trace
  have a := (ok f w.left (w.lenL ▸ (by omega : critical R≤C)) w.boxL).mpr ((eq f).mpr w.good)
  rw [w.lenL,←w.lenR,e] at a
  have b := (ok g w.right (w.lenR ▸ (by omega : critical R≤C)) w.boxR).mp a
  exact (w.bad ((eq g).mp b)).elim

theorem sufficient (a : Account) (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState)
    (h : possible R C) (l : Pocket.budget R≤n) : Motion P R C n :=
  ⟨test R n,fun f d c b => (test_iff a h l d c b).trans (eq f).symm⟩

theorem criterion (a : Account) (d : Examples)
    (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    (Motion P R C (Pocket.budget R) ↔ possible R C) ∧
    ((∃ m, Motion P R C m) ↔ possible R C) ∧
    (Full P R C ↔ possible R C) := by
  have yes (h : possible R C) : Motion P R C (Pocket.budget R) :=
    sufficient a eq h (Nat.le_refl _)
  exact ⟨⟨fun h => necessary d eq (detailed h),yes⟩,
    ⟨fun ⟨_,h⟩ => necessary d eq (detailed h),fun h => ⟨_,yes h⟩⟩,
    ⟨necessary d eq,fun h => detailed (yes h)⟩⟩

#print axioms detailed
#print axioms edge_pair
#print axioms necessary
#print axioms sufficient
#print axioms criterion
end LangtonsAnt.Pigment.Parallax
