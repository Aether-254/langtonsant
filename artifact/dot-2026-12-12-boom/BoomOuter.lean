import BoomGates
import BoomRepeat

/-!
# Eliminating both even perches at index 36

In each corridor the last approach would require a black
site that was white at index 28. Its only possible earlier
visit is four updates before the required read, with a
forbidden incoming turn.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem keep (h : (run s 35).pos=p) (m : (run s 31).pos≠p) :
    (run s 35).board p=(run s 28).board p := by
  apply Spar.carry (by decide) h
  intro i b l g
  have x := Mast.equal (g.trans h.symm)
  exact m (by rw [←show i=31 by omega];exact g)

theorem low (a : Extent s) (h : Pin s 36 (0,0) .east) : False := by
  have b : (run s 35).board (-1,0)=false :=
    (keep (Spar.prior (i:=35) h) a.down31).trans
      ((a.guard.pass.protect (by decide)).trans a.chart.a)
  obtain ⟨p,c⟩ := under (i:=33) h b a.down33
  have y : (run s 28).board (-1,-1)=false :=
    (a.guard.pass.protect (by decide)).trans a.chart.b
  exact forbid (i:=28) p c (by decide) (by decide) y (even a.chart (by decide))
    (a.limit (by decide) (by decide)) (a.limit (by decide) (by decide))

theorem high (a : Extent s) (h : Pin s 36 (-2,2) .east)
    (w : (run s 33).pos≠(-2,3)) : False := by
  have b : (run s 35).board (-3,2)=true :=
    (keep (Spar.prior (i:=35) h) a.up31).trans
      ((a.guard.pass.protect (by decide)).trans a.chart.c)
  have j : (run s 34).pos=(-3,3) := (Spar.upper (i:=34) h b).1
  have z := horizontal (i:=33) j (even a.chart (by decide)) w
  have p : (run s 33).pos=(-4,3) := Spar.prior (i:=33) z
  have k : (run s 33).board (-4,3)=false := by
    refine (Spar.carry (k:=28) (by decide) p ?_).trans
      ((a.guard.pass.protect (by decide)).trans a.chart.e)
    intro i l m g
    have x := Mast.equal (g.trans p.symm)
    exact a.up29 (by rw [←show i=29 by omega];exact g)
  obtain ⟨u,c⟩ := under (i:=31) z k a.up31
  have y : (run s 28).board (-4,2)=false :=
    (a.guard.pass.protect (by decide)).trans a.chart.d
  apply forbid (i:=26) u c (by decide) (by decide) y (even a.chart (by decide)) a.west
  intro m
  have x := a.low26;rw [m] at x;exact absurd x (by decide)

theorem impossible (a : Extent s) (h : Spar.Anchor s 36)
    (w : (run s 33).pos≠(-2,3)) : False := by
  have v := h.residue
  rcases h.perch a.trace (by decide) with q|q|q
  · exact low a ⟨q,h.face⟩
  · rw [q] at v;simp only at v;omega
  exact high a ⟨q,h.face⟩ w

#print axioms keep
#print axioms low
#print axioms high
#print axioms impossible
end LangtonsAnt.Pigment.Boom
