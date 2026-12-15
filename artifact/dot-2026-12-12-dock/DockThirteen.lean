import DockOutcome
import DockChart

/-!
# Thirteen active additions suffice

Use the phase starting at offset 78 of Seal.hue (offset 80 of
standardColor). Pose translation starts immediately at the cut;
the phase-zero standard anchor is 24 updates later.
-/
namespace LangtonsAnt.Pigment.Dock
open Fuse Dial Ledger Graft Strata Chronicle
set_option maxHeartbeats 850000
variable {s : State} {f : FiniteState} {i : Fin 104}
  {x : Stream} {N C D : Nat}

def pilot := centre (bare 78)

theorem usable : Template pilot := at_phase (finite.mpr candidate.1)
theorem phase_cost (i : Fin 104) : (centre (bare i)).black.length=(mask i).length :=
  centre_cost (bare i)
theorem cost : pilot.black.length=13 := by
  rw [pilot,phase_cost,candidate.2.2.2]

theorem frequency : Signal pilot.toState 78 := by
  rw [pilot,centre_state]
  intro k
  rw [aligned_color,bare_signal 78 k]

theorem launch_clock (f : FiniteState) (h : Signal f.toState 78) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom f.toState 0 104 v ∧
      StandardHighwayFrom f.toState 24 v := by
  obtain ⟨v,d,p⟩ := h.highway
  refine ⟨v,d,p,fun k _ => p k (Nat.zero_le _),?_⟩
  intro j
  rw [h,Seal.hue,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show ((78 : Fin 104).val+(24+j)+2)%104=j%104 by
    change (78+(24+j)+2)%104=j%104;omega]

theorem lift (f : FiniteState) (N R : Nat) :
    ∃ g, Extension f g N R 13 ∧ ∃ t>N, Protected (run g.toState t) ∧
      Signal (run g.toState t) 78 ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState t 104 v ∧
        StandardHighwayFrom g.toState (t+24) v := by
  obtain ⟨t,n,r,Y,p⟩ := Graft.prepared f N R
  let g := attach f pilot (radiusFor f N R) r Y
  have e : Extension f g N R 13 := by
    rw [←cost]
    exact usable.ext p.enough p.original (by omega) (by unfold radiusFor;omega)
  have w : Signal (run g.toState t) 78 := by
    intro k
    have c := usable.colors p.enough p.original k
    rw [frequency k] at c
    unfold readColor at c ⊢
    rwa [run_add] at c
  have a : Signal (g.run t).toState 78 := by rw [FiniteState.toState_run];exact w
  obtain ⟨v,d,h,z⟩ := launch_clock _ a
  rw [FiniteState.toState_run] at h z
  refine ⟨g,e,t,n,(signal w).mpr (finite.mpr candidate.1),w,v,d,?_,z.of_run⟩
  intro m l
  obtain ⟨j,rfl⟩ := Nat.le.dest l
  simpa only [←run_add,Nat.add_assoc] using h j (Nat.zero_le _)

theorem distant (f : FiniteState) (N R : Nat) : ∃ g, Extension f g N R 13 := by
  obtain ⟨g,a,_⟩ := lift f N R
  exact ⟨g,a⟩

theorem any_price (p : Physical x) (l : Strata.price x N+13≤D) :
    ∃ z, Good (Minimal D) z ∧ Near z x N :=
  usable.any_price p (by rwa [cost])

theorem accumulation (h : Cap C x) (l : C+13≤D) :
    derive (Good (Minimal D)) x :=
  usable.accumulation h (by rwa [cost]) (by omega)

#print axioms usable
#print axioms cost
#print axioms frequency
#print axioms launch_clock
#print axioms lift
#print axioms distant
#print axioms any_price
#print axioms accumulation
end LangtonsAnt.Pigment.Dock
