import ClockCumulative

/-!
# A square obstruction exactly splits an arbitrary cost

A cost whose unit-square sums vanish after multiplication by four
is a sum of two alternating stripe costs and a pointwise 4-torsion
cost. No regularity assumption on the cost or modulus is needed.
-/
namespace LangtonsAnt.ReadClock

def SquareRule (m : Int) (C : Point → Int) : Prop :=
  ∀ x y, m ∣ 4 * (C (x,y) + C (x+1,y) + C (x,y+1) + C (x+1,y+1))

private def parity (u : Int) : Int := if u%2=0 then 1 else -1

private theorem parity_next (u : Int) : parity (u+1) = -parity u := by
  unfold parity
  split <;> split <;> omega

def stripeX (C : Point → Int) (q : Point) : Int := parity q.2 * C (q.1,0)

def stripeY (C : Point → Int) (q : Point) : Int :=
  parity q.1 * (C (0,q.2) - parity q.2 * C (0,0))

def rest (C : Point → Int) (q : Point) : Int := C q - stripeX C q - stripeY C q

theorem up (C : Point → Int) (x y : Int) :
    stripeX C (x,y+1) = -stripeX C (x,y) := by
  simp only [stripeX,parity_next,Int.neg_mul]

theorem right (C : Point → Int) (x y : Int) :
    stripeY C (x+1,y) = -stripeY C (x,y) := by
  simp only [stripeY,parity_next,Int.neg_mul]

theorem rest_square {m : Int} {C : Point → Int} (h : SquareRule m C) :
    SquareRule m (rest C) := by
  intro x y
  apply carry (h x y)
  simp only [rest,up,right]
  omega

private theorem ground (C : Point → Int) (x : Int) : rest C (x,0) = 0 := by
  have hp : parity 0 = 1 := by decide
  simp only [rest,stripeX,stripeY,hp,Int.one_mul,Int.sub_self,Int.mul_zero]

private theorem base (C : Point → Int) (y : Int) : rest C (0,y) = 0 := by
  have hp : parity 0 = 1 := by decide
  simp only [rest,stripeX,stripeY,hp,Int.one_mul,Int.sub_self]

theorem rest_order {m : Int} {C : Point → Int} (h : SquareRule m C) (q : Point) :
    m ∣ 4 * rest C q := by
  have cols : ∀ x y : Int, m ∣ 4*rest C (x,y) + 4*rest C (x+1,y) := by
    intro x
    apply along_line (fun y => 4*rest C (x,y) + 4*rest C (x+1,y))
    · simp [ground]
    · intro y
      exact carry (rest_square h x y) (by omega)
  obtain ⟨x,y⟩ := q
  exact along_line (fun t => 4*rest C (t,y)) (by simp [base]) (fun i => cols i y) x

def adjust (C : Point → Int) (q : Point) (d : Direction) : Int :=
  if d.horizontal then -stripeY C q else -stripeX C q

theorem adjust_step (C : Point → Int) (p : Point) (d : Direction) (b : Bool) :
    adjust C (move p (turn b d)) (turn b d) - adjust C p d = stripeX C p + stripeY C p := by
  obtain ⟨x,y⟩ := p
  have hd : stripeX C (x,y-1) = -stripeX C (x,y) := by
    have hh := up C x (y-1)
    rw [show y-1+1=y by omega] at hh
    omega
  have hw : stripeY C (x-1,y) = -stripeY C (x,y) := by
    have hh := right C (x-1) y
    rw [show x-1+1=x by omega] at hh
    omega
  cases d <;> cases b <;>
    simp [adjust,turn,move,Direction.horizontal,Direction.right,Direction.left,
      up,right,hd,hw] <;> omega

end LangtonsAnt.ReadClock
