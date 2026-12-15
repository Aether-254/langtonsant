import KeelBoot

/-!
# Four active additions at arbitrarily large radius force a highway

The time t at which the head first leaves the selected square is
not bounded a priori. The marked cells are all exposed by t+58;
a 104-step translation is guaranteed from t+207, and the requested
phase-zero anchor from t+309. None of these times is assumed earliest.
-/
namespace LangtonsAnt.Pigment.Keel
open Ledger Dock Graft Strata Chronicle
set_option maxHeartbeats 820000
variable {x : Stream} {N C D : Nat}

structure Launch (f g : FiniteState) (N R K t : Nat) (r : Direction) (Y : Int) : Prop where
  exit : Exit f.toState K t r Y
  pose : Match f g t
  added : g.black=f.black++patch starter K r Y
  narrow : ∀ p∈patch starter K r Y, K<Palette.norm p ∧ Palette.norm p≤K+3
  exposed : ∀ p∈patch starter K r Y,
    ∃ j∈[1,22,32,58], (run g.toState (t+j)).pos=p
  extension : Extension f g N R 4
  shielded : Protected (run g.toState t)
  phase : Fuse.Signal (run g.toState (t+207)) 0
  highway : ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState (t+207) 104 v ∧
    StandardHighwayFrom g.toState (t+309) v

theorem lift (f : FiniteState) (N R : Nat) :
    ∃ g, ∃ t>N, ∃ r Y, Launch f g N R (radiusFor f N R) t r Y := by
  obtain ⟨t,n,r,Y,p⟩ := Graft.prepared f N R
  have phase := traces usable p.enough p.original checked.2.1
  exact ⟨attach f starter (radiusFor f N R) r Y,t,n,r,Y,
    p.original, usable.keep p.original, rfl,
    fun _ h => shell p.original.side h,
    fun _ h => exposure p.enough p.original h,
    usable.ext p.enough p.original (by omega) (by unfold radiusFor;omega),
    shield usable p.enough p.original,phase,clocked phase⟩

theorem distant (f : FiniteState) (N R : Nat) :
    ∃ g, Extension f g N R 4 := by
  obtain ⟨g,_,_,_,_,p⟩ := lift f N R
  exact ⟨g,p.extension⟩

theorem any_price (p : Physical x) (l : Strata.price x N+4≤D) :
    ∃ z, Good (Minimal D) z ∧ Near z x N :=
  usable.any_price p l

theorem accumulation (h : Cap C x) (l : C+4≤D) :
    derive (Good (Minimal D)) x :=
  usable.accumulation h l (by omega)

#print axioms lift
#print axioms distant
#print axioms any_price
#print axioms accumulation
end LangtonsAnt.Pigment.Keel
