import GraftUses
import GraftWords

/-!
# A graft with no inactive marks

When all old marks have been read before departure, the new list
is exhausted at precisely t+78 reads, where t is the first exit.
Such lists in the north-facing frame are minimal realizations of
their entire tapes.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Ledger Strata
set_option maxHeartbeats 700000
variable {f : FiniteState} {K t N R M C : Nat} {r : Direction} {Y : Int}

theorem Installation.exhaustion (a : Installation f K t r Y)
    (p : Covered f N) (u : N≤t) :
    Covered (plant f K r Y) M ↔ t+78≤M := by
  refine ⟨?_,fun l => (a.coverage p u).mono l⟩
  intro c
  obtain ⟨x,h,b⟩ := a.last
  apply Nat.le_of_not_lt
  intro d
  exact b ((c x (List.mem_append_right f.black h)).mono (by omega))

theorem Installation.minimal (a : Installation f K t r Y) (p : Covered f N) (u : N≤t)
    (base : frame f) (d : f.black.Nodup) :
    Good (Minimal (f.black.length+14)) (trace (plant f K r Y)) := by
  rw [←exact_price f K r Y]
  exact ⟨visible_min (f:=plant f K r Y) base (clean d a.enough _ _) (a.coverage p u),
    standard_trace.mpr (standard a.future)⟩

theorem active (f : FiniteState) (prior : Covered f M) (base : frame f)
    (d : f.black.Nodup) (N R : Nat) :
    ∃ g, Extension f g N R ∧ Good (Minimal (f.black.length+14)) (trace g) ∧
      ∃ t>N, ∀ k, Covered g k ↔ t+78≤k := by
  obtain ⟨t,l,r,Y,a⟩ := prepared f (N+M) R
  exact ⟨_,a.gives (by omega) (by unfold radiusFor;omega),
    a.minimal prior (by omega) base d,t,by omega,fun _ => a.exhaustion prior (by omega)⟩

theorem minimum_patch {x : Stream} (h : Local x N C) (R : Nat) :
    ∃ g, Extension (board x N) g N R ∧ Good (Minimal (price x N+14)) (trace g) ∧
      Near (trace g) x N := by
  obtain ⟨g,u,v,_⟩ := active (board x N) h.realize.2.2 ⟨rfl,rfl⟩ (Ledger.distinct _) N R
  exact ⟨g,u,v,u.near h.realize.1⟩

#print axioms Installation.exhaustion
#print axioms Installation.minimal
#print axioms active
#print axioms minimum_patch
end LangtonsAnt.Pigment.Graft
