import ReeveLoop
import YokeBound

/-!
# Three exposure counts force a 34-update gap

The argument uses no color assumption on the two old-loop
cells below the sweep. A hypothetical central pivot at 30
requires a white approach at 29, impossible after the drop.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem early (a : Spar.Chart s) (l : 20≤i) (m : i≤23) :
    (run s i).pos.1≤ -3 := by
  have h := Wake.travel (run s 20) (i-20)
  rw [←run_add,show 20+(i-20)=i by omega,a.start.atP,a.start.face,
    show tax .west=1 by rfl] at h
  have b := Boom.bit (run s i).dir
  simp only at h;omega

theorem block (a : Spar.Chart s) (d : Yoke.Drops s) (x : Pin s 30 (-1,1) .east)
    (w : (run s 29).board (-2,1)=false) : False := by
  refine forbid (i:=23) (k:=20) (Boom.even a (by decide)) ?_ ?_ a.center (by decide) ?_ x w
  · intro h
    have v := d.limit (i:=24) (by decide)
    rw [h] at v;exact absurd v (by decide)
  · intro h
    have v := early (i:=23) a (by decide) (by decide)
    rw [h] at v;exact absurd v (by decide)
  intro j l m h
  have b := early a l (by omega)
  rw [h] at b;exact absurd b (by decide)

theorem bound (w : Span f r u v p q) (b : Jib.Bare f.toState u r p) : u+34≤v := by
  have h := Yoke.bound w b
  have g := Mast.parity w
  apply Nat.le_of_not_gt
  intro c
  have a := Jib.chart w.first b
  have m : Tern.Trace (viewed f.toState u r p) 23 :=
    a.trace.walk a.start.atP (by decide)
  have e : v=u+30+2 := by omega
  have x := (Spar.anchor w e).1.center m (by decide) (by decide)
  exact block a (Yoke.drops w.first b) x
    (Spar.middle (i:=28) w e (by decide) a.early x.atP)

theorem next (z : Span f r t u o p) (l : u≤t+24) (w : Span f r u v p q) : u+34≤v :=
  bound w (Jib.bare z l)

#print axioms early
#print axioms block
#print axioms bound
#print axioms next
end LangtonsAnt.Pigment.Reeve
