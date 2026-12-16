import SparWindow

/-!
# A window whose frontier H was never reached before t

Kinetic alignment is measured in the chart of the entire window.
No initial-ink vacancy inside a finite rectangle suffices on its
own: the whole earlier trajectory must be strictly below H.
-/
namespace LangtonsAnt.Pigment.SparRate
open Palette Inlet Tack
open Cairn (chart)
set_option maxHeartbeats 775000
variable {f : FiniteState} {r : Direction} {H : Int} {t v : Nat}

theorem frontier (b : 2*(radius f:Int)+3<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    12*(Bight.level r (run f.toState v).pos-H) ≤ (v:Int)-t+
      (if (H+1)%2=axisParity (chart f.toState r) then 14 else 25) := by
  by_cases h : Bight.level r (run f.toState v).pos≤H
  · split <;> omega
  split
  next e =>
    obtain ⟨j,p,w,z,m⟩ := FinReach.pick (f:=f) (v:=v) (r:=r) (H:=H) (by omega) e (by omega)
    have s : t≤j := Nat.le_of_not_lt fun k => by
      have q := g j k
      rw [z.endAt,m] at q;omega
    have x := any ⟨z,by omega⟩ w
    omega
  next e =>
    have phase := Cairn.phase f.toState r
    unfold Cairn.bit at phase
    obtain ⟨j,p,w,z,m⟩ := FinReach.pick (f:=f) (v:=v) (r:=r) (H:=H+1)
      (by omega) (by omega) (by omega)
    have s : t<j := FinReach.later (by omega) g (by rw [z.endAt,m];omega)
    have x := any ⟨z,by omega⟩ w
    omega

#print axioms frontier
end LangtonsAnt.Pigment.SparRate
