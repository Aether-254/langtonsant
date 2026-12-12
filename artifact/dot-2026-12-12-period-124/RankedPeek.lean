import RankedShape

/-!
# Lookahead from lane cardinalities

If the two near counts in one lane are i and o, and the far counts
are a and b, the number of through visits q has parity i+o. There are
at least |i−o| such visits and q ≥ (i+o+2p)/3 rounded down. Hence the
outward incidences a+b must be at least q and at least 4q−2p−i−o.
The resulting lower bound works before any matrix closure. Two
adjacent crossing charges also cover either outward lane total.
-/
namespace LangtonsAnt.RankPorts.Peek

def bit (p : Bool) := if p then 1 else 0

def laneMin (p : Bool) (i o : Nat) : Nat :=
  let n := max (max (i-o) (o-i)) ((i+o+2*bit p)/3)
  let q := n + (n+i+o)%2
  max q (4*q-(i+o+2*bit p))

def pace (p : Bool) (j : Nat) := max 1 ((j + 2*bit p)/3)

def first (p : Bool) (x : Shape) :=
  max 1 ((laneMin p x.i x.u + laneMin p x.j x.v + 1)/2)

def pair (p : Bool) (x : Shape) :=
  max (max (laneMin p x.i x.u) (laneMin p x.j x.v))
    (first p x + pace (!p) (first p x))

def reserve (n : Nat) (p : Bool) (x : Shape) :=
  if n = 0 then 0 else if n = 1 then first p x else pair p x + (n-2)

def valid (x : Shape) := x.i + x.j = x.u + x.v

def total (x : Shape) := x.i + x.j

def shift (p : Bool) (y : Shape) : Shape :=
  if p then ⟨y.v, y.u, y.i, y.j⟩ else ⟨y.u, y.v, y.j, y.i⟩

theorem lane_ok {p : Bool} {i o a b : Nat} (h : laneOK p i o a b = true) :
    laneMin p i o ≤ a+b ∧ i ≤ o+a+b ∧ o ≤ i+a+b ∧ i+o+2*bit p ≤ 3*(a+b)+2 := by
  simp only [laneOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  let q := (i+a+bit p)/2
  let k := max (max (i-o) (o-i)) ((i+o+2*bit p)/3)
  have h₀ : bit p ≤ 1 := by unfold bit; split <;> omega
  have hh : i ≤ q+o ∧ o ≤ q+i ∧ q ≤ a+b ∧ (q+i+o)%2 = 0 := by
    unfold q bit
    omega
  have hk : k ≤ q := by unfold k; unfold q at *; omega
  have he : k + (k+i+o)%2 ≤ q := by omega
  change max (k + (k+i+o)%2) (4*(k + (k+i+o)%2)-(i+o+2*bit p)) ≤ a+b ∧ _
  unfold q at *
  omega

theorem shift_total (p : Bool) (y : Shape) (hy : valid y) : total (shift p y) = total y := by
  unfold valid at hy
  cases p <;> simp [shift, total] <;> omega

theorem shift_valid (p : Bool) (y : Shape) (hy : valid y) : valid (shift p y) := by
  unfold valid at hy
  cases p <;> simp [shift, valid] <;> omega

theorem first_ok {p : Bool} {x y : Shape} (h : compatible p x y = true)
    (hx : valid x) (hy : valid y) (hj : 0 < total y) :
    first p x ≤ total y ∧ pace p (total x) ≤ total y := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := lane_ok l
  have h₂ := lane_ok r
  unfold valid at hx hy
  unfold total at hj
  unfold first pace total
  omega

private theorem two_incidence {p : Bool} {y z : Shape}
    (hy : valid y) (hz : valid z) (h : compatible (!p) (shift p y) z = true) :
    y.i + y.u ≤ total y + total z ∧ y.j + y.v ≤ total y + total z := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := (lane_ok l).2
  have h₂ := (lane_ok r).2
  unfold valid at hy hz
  unfold total
  cases p <;> simp only [shift, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ <;> omega

theorem pair_ok {p : Bool} {x y z : Shape}
    (hx : valid x) (hy : valid y) (hz : valid z)
    (hj : 0 < total y) (hk : 0 < total z)
    (h : compatible p x y = true) (h' : compatible (!p) (shift p y) z = true) :
    pair p x ≤ total y + total z := by
  have h₁ := (first_ok h hx hy hj).1
  have h₂ := (first_ok h' (shift_valid p y hy) hz hk).2
  rw [shift_total p y hy] at h₂
  have h₃ := two_incidence hy hz h'
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have hl := (lane_ok l).1
  have hr := (lane_ok r).1
  unfold pace at h₂
  unfold pair pace
  omega

theorem shape_shift (s p : Bool) (f : Ports Int) :
    shape (transfer s p f) = shift p (shape f) := by
  cases p <;> simp [shape, transfer, previousLane, shift]

end LangtonsAnt.RankPorts.Peek
