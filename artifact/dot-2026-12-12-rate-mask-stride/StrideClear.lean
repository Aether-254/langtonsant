import StrideSpeed

/-!
# An exact ceiling and early clearing of the final backward reach
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

def gaps (p a : Nat) := (retreat p a+a-1)/a

/-- The post at gap D has advanced by D·a. The last 2D·a ticks
before it cannot reach strictly west of the original post. -/
def window (p a : Nat) := tick p (gaps p a)-2*(gaps p a*a)

def limit (p a : Nat) := 2^window p a

variable {s : State} {p a n : Nat}

theorem gaps_iff (ha : 0<a) : gaps p a≤n ↔ retreat p a≤n*a := by
  rw [gaps,Nat.div_le_iff_le_mul ha]
  omega

theorem window_eq (p a : Nat) : window p a=2*(p-a)*gaps p a := by
  unfold window tick
  rw [Nat.mul_comm (gaps p a) a,←Nat.mul_assoc 2 a,←Nat.sub_mul,Nat.mul_sub]

theorem Rail.guard (h : Rail s p a) (hn : window p a≤n) : s.pos.1≤(run s n).pos.1 := by
  obtain ⟨ha,hp,_⟩ := h.price
  let D := gaps p a
  by_cases he : n<tick p D
  · have ht := travel s (Nat.le_of_lt he)
    have hx := h.at_post D
    change tick p D-2*(D*a)≤n at hn
    omega
  have hz : 0<2*p := by omega
  let i := n/(2*p)
  have hd : D≤i := (Nat.le_div_iff_mul_le hz).mpr
    (by rw [Nat.mul_comm];exact Nat.le_of_not_gt he)
  have hh := h.inside (i:=i) (Nat.mul_div_le n (2*p)) (Nat.lt_mul_div_succ n hz)
  have hj := (gaps_iff ha).mp hd
  have hx := h.at_post i
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.gaps_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.window_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.guard
