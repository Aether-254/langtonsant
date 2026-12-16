import YokeLow

/-!
# The 28-pivot clock cannot be met at the origin

Reaching x=0 at step 28 would saturate horizontal speed.
Both approaching cells are still white. These two colors are
incompatible with an east approach under saturation.
-/
namespace LangtonsAnt.Pigment.Yoke
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem limited (a : Spar.Chart s) (l : 20≤i) (m : i≤25) :
    (run s i).pos.1≤ -2 := by
  have h := Wake.travel (run s 20) (i-20)
  rw [←run_add,show 20+(i-20)=i by omega,a.start.atP,a.start.face,
    show tax .west=1 by rfl] at h
  have b : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at h;omega

theorem origin (a : Spar.Chart s) (h : Pin s 28 (0,0) .east) : False := by
  have q : (run s 27).pos=(-1,0) := Spar.prior (i:=27) h
  have c : (run s 27).board (-1,0)=false := by
    refine (Spar.carry (k:=20) (by decide) q ?_).trans a.a
    intro i l m w
    have b := limited a l (by omega)
    rw [w] at b;exact absurd b (by decide)
  have r : (run s 26).pos=(-1,-1) := (Spar.lower (i:=26) h c).1
  have v : (run s 26).board (-1,-1)=false := by
    refine (Spar.carry (k:=20) (by decide) r ?_).trans a.b
    intro i l m w
    have b := limited a l (by omega)
    rw [w] at b;exact absurd b (by decide)
  have y := limited (i:=25) a (by decide) (by decide)
  exact Spar.noWhite (i:=25) h (by omega) c v

theorem impossible (a : Spar.Chart s) (d : Drops s) (h : Spar.Anchor s 28) : False := by
  have m : Tern.Trace s 21 := a.trace.walk a.start.atP (by decide)
  have v := h.residue
  rcases h.perch m (by decide) with q|q|q
  · exact origin a ⟨q,h.face⟩
  · rw [q] at v;simp only at v;omega
  exact outer a d ⟨q,h.face⟩

#print axioms limited
#print axioms origin
#print axioms impossible
end LangtonsAnt.Pigment.Yoke
