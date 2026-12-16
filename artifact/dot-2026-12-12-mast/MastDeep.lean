import MastShallow

/-!
# Locating the earlier pivot in the deep retreat

The final pivot must have first coordinate −2 by an upper
travel bound and the earlier-pivot credit. The identical visit
is necessarily at time 12; the two steps into it are eastward
in their horizontal component.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 790000
variable {s : State} {a : Int} {k i : Nat} {p q : Point} {d : Direction}

theorem from_left (h : move p d=q) (b : p.1<q.1) : d=.east := by
  subst q
  cases d <;> first | rfl | (simp only [move] at b;omega)

theorem deep (a : Wake.Lamps s) (z : Anchor s) (h : Pin s 16 (-4,2) .west)
    (g : Wake.Floor s (-2)) :
    (run s 20).pos.1= -2 ∧ Pin s 12 (-2,2) .east := by
  obtain ⟨i,b,m⟩ := z.hit
  have y := z.level
  have c := g i (by omega) (by rw [m,y];omega)
  rw [m] at c
  have l := line (a:= -2) h (by decide) 20 (by decide)
  rw [z.face,show tax .east=1 by rfl] at l
  have p : (run s 20).pos.1= -2 := by omega
  refine ⟨p,?_⟩
  have eq : i=12 := by
    have v := equal m
    have w := a.retreat.2.2
    by_cases d : i=0
    · rw [d,a.zero.atP] at m
      rw [←m] at p
      exact absurd p (by decide)
    by_cases j : i<10
    · have x := w i (by omega) j
      rw [m] at x;omega
    omega
  have r : (run s 12).pos=(-2,2) := by
    rw [←eq,m]
    unfold weight at y
    apply Prod.ext <;> simp only <;> omega
  have u := Wake.travel (run s 8) 3
  rw [←run_add,show 8+3=11 by rfl,a.retreat.1.atP,a.retreat.1.face,
    show tax .west=1 by rfl] at u
  have w : tax (run s 11).dir≤1 := by unfold tax;split <;> omega
  refine ⟨r,from_left (move_into s 11) ?_⟩
  rw [show 11+1=12 by rfl,r]
  simp only at u ⊢
  omega

#print axioms from_left
#print axioms deep
end LangtonsAnt.Pigment.Mast
