import ClockCumulative
import MaxClock

/-!
# Every 4-torsion site cost has an additive clock

The coefficient and endpoint potential use finite horizontal and
vertical sums from the axes. Hence they make sense even for a cost
which is nonzero everywhere. Here 4-torsion means m divides 4*C(q).
-/
namespace LangtonsAnt.ReadClock

def horizontalSum (C : Point → Int) (p : Point) : Int :=
  primitive (fun x => C (x,p.2)) p.1

def verticalSum (C : Point → Int) (p : Point) : Int :=
  primitive (fun y => C (p.1,y)) p.2

private def flux (x y c : Int) : Direction → Int
  | .east  => -2*x
  | .west  => -2*(x+c)
  | .north => -2*y
  | .south => -2*(y+c)

private def reverse : Direction → Direction
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

def flow (C : Point → Int) (p : Point) (d : Direction) : Int :=
  flux (horizontalSum C p) (verticalSum C p) (C p) d

def payment (a : Int) (C : Point → Int) (p : Point) : Int :=
  face a p * C p + 2*(horizontalSum C p + verticalSum C p)

private theorem portal (C : Point → Int) (p : Point) (d : Direction) :
    flow C (move p d) d = flux (horizontalSum C p) (verticalSum C p) (C p) (reverse d) := by
  obtain ⟨x,y⟩ := p
  cases d <;> simp only [move,flow,horizontalSum,verticalSum,reverse,flux]
  · rw [primitive_next]
  · rw [primitive_next]
  · rw [primitive_prev (fun t => C (x,t)) y]
  · rw [primitive_prev (fun t => C (t,y)) x]

private theorem flux_step {m : Int} (x y c : Int) (d : Direction) (b : Bool)
    (hx : m ∣ 4*x) (hy : m ∣ 4*y) (hc : m ∣ 4*c) :
    m ∣ c + -flux x y c (reverse (turn b d)) - -flux x y c d -
      turnSign b * ((if d.horizontal then 1 else -1)*c + 2*(x+y)) := by
  cases d <;> cases b <;> simp only [flux,reverse,Direction.horizontal,
    turn,Direction.right,Direction.left,turnSign,Bool.false_eq_true,ite_false,ite_true]
  · exact carry (Int.dvd_sub hc hy) (by omega)
  · exact carry hx (by omega)
  · exact carry (Int.dvd_sub (Int.dvd_zero m) hx) (by omega)
  · exact carry (Int.dvd_add hc hy) (by omega)
  · exact carry (Int.dvd_sub (Int.dvd_zero m) hy) (by omega)
  · exact carry hx (by omega)
  · exact carry (Int.dvd_sub (Int.dvd_zero m) hx) (by omega)
  · exact carry hy (by omega)

theorem torsion_clock {m : Int} {C : Point → Int} (a : Int) (h : ∀ q, m ∣ 4 * C q) :
    Additive m a C (payment a C) (flow C) := by
  intro q d hd b
  have he : face a q = if d.horizontal then 1 else -1 := by
    unfold face
    cases hh : d.horizontal <;> simp [hh] at hd ⊢ <;> omega
  unfold payment
  rw [portal,he]
  apply Int.emod_eq_zero_of_dvd
  exact flux_step _ _ _ _ _
    (primitive_order (fun x => C (x,q.2)) (fun _ => h _) q.1)
    (primitive_order (fun y => C (q.1,y)) (fun _ => h _) q.2) (h q)

end LangtonsAnt.ReadClock
