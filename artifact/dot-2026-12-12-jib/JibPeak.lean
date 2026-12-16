import JibClimb

/-!
# Crossing under the western pivot

After the first hit at 14 the path descends and heads west.
The last pre-pivot contact recorded on the height line is that
same point; the final approach has a white lower-left neighbor.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem Peak.lower (y : Peak s) (a : Wake.Lamps s) (c : Wake.Pale s)
    (v : s.board (-3,3)=false) :
    Pin s 15 (-3,2) .south ∧ Pin s 16 (-4,2) .west ∧ Pin s 17 (-4,3) .north ∧
      Pin s 18 (-5,3) .west ∧ (run s 18).board (-4,3)=false := by
  have w : (run s 14).board (-3,3)=false := by
    rw [board_unchanged_of_avoids]
    · exact v
    intro i l h
    by_cases b : i=0
    · rw [b,a.zero.atP] at h;exact absurd h (by decide)
    have g := y.below a i (by omega) l
    rw [h] at g;exact absurd g (by decide)
  have r := y.top
  have p : Pin s 15 (-3,2) .south := r.next w
  have x : (run s 15).board (-3,2)=false := by
    have b : (run s 8).board (-3,2)=false := by rw [a.retreat.2.1];exact c.x
    refine (Spar.carry (k:=8) (by decide) p.atP ?_).trans b
    intro i l m h
    have e := Mast.equal (h.trans p.atP.symm)
    rw [show i=11 by omega,y.lap.atP] at h
    exact absurd h (by decide)
  have q : Pin s 16 (-4,2) .west := p.next x
  have h : Pin s 17 (-4,3) .north := q.next (p.keep (r.keep y.a (by decide)) (by decide))
  have d := q.keep (p.keep (r.keep y.b (by decide)) (by decide)) (by decide)
  exact ⟨p,q,h,h.next d,h.toggle d⟩

theorem western (a : Wake.Lamps s) (c : Wake.Pale s) (w : ¬Wake.Switch s)
    (z : Spar.Anchor s 22) (v : s.board (-3,3)=false) : Shelf s (-3) := by
  obtain ⟨m,b⟩ := early a z
  have y := climb (detour a c w b) b
  have g : Pin s 22 (-3,3) .east := ⟨m.symm.trans y.top.atP,z.face⟩
  obtain ⟨x,q,h,k,d⟩ := y.lower a c v
  refine ⟨g.atP,?_⟩
  intro i l t
  by_cases e : 18≤i
  · have f := clear (a:=-3) k (by decide) (by decide) g d e l;omega
  by_cases f : i=0
  · rw [f,a.zero.atP];exact .inl rfl
  by_cases n : i<14
  · have j := y.below a i (by omega) n;omega
  rcases (show i=14 ∨ i=15 ∨ i=16 ∨ i=17 by omega) with rfl|rfl|rfl|rfl
  · rw [y.top.atP];exact .inr rfl
  · rw [x.atP] at t;exact absurd t (by decide)
  · rw [q.atP] at t;exact absurd t (by decide)
  rw [h.atP] at t;exact absurd t (by decide)

#print axioms Peak.lower
#print axioms western
end LangtonsAnt.Pigment.Jib
