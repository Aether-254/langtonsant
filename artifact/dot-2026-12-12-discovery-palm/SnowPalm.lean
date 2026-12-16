import SnowTwinChart

/-!
# The thirty-five-query all-fresh vertex

An explicit finite seed attains the integer all-fresh ceiling at
12 marks. Only the distinct-query count of this one seed needs
computation. Whiteness and lack of revisits then follow from the
general estimates.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey Ink

def palm : FiniteState :=
  ⟨[(0,-1),(-1,-1),(-1,0),(0,1),(1,1),(2,0),(3,-1),
    (4,-2),(4,-3),(3,-4),(2,-4),(2,-3)],(0,0),.north⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem palm_checked : palm.black.Nodup ∧ palm.black.length=12 ∧
    reach palm.toState 35=35 := by
  decide +kernel

theorem palm_queries : (∀ i, i<35 → First palm.toState i) ∧
    white palm.toState 35=23 := by
  obtain ⟨_,hb,hv⟩ := palm_checked
  constructor
  · intro i hi
    apply fresh_iff.mp
    have hg := (gap palm.toState (i+1) (35-(i+1))).2
    rw [Nat.add_sub_of_le hi] at hg
    have := Tiny.size palm.toState i
    cases he : Survey.fresh palm.toState i with
    | true => rfl
    | false =>
      have h : reach palm.toState (i+1)=reach palm.toState i := by
        unfold reach;rw [advance,he];rfl
      omega
  · have := Square.simple hv
    have := charge (s:=palm.toState) (ps:=palm.black) (fun _ h => of_decide_eq_true h) 35
    omega

theorem palm_full : Full 12 := ⟨palm,palm_checked⟩

theorem through_thirteen {B : Nat} (hb : B≤13) : Full B := by
  by_cases he : B=12
  · rw [he];exact palm_full
  exact complete (by unfold Settled;omega)

theorem price_thirteen {B p q : Nat} (hb : B≤13) (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ i, q*reach f.toState i≤p*i+C) ↔ cost B p q≤C :=
  conditional (by omega) hq hl (through_thirteen hb) C

#print axioms palm_checked
#print axioms palm_queries
#print axioms palm_full
#print axioms through_thirteen
#print axioms price_thirteen
end LangtonsAnt.Oblique.Clock.Snow.Helix
