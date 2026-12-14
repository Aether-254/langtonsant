import RootSpacing

/-!
# Interpolating through the same attained corner

Line a b v n u k says that (v,n) lies below the line of slope a/b
through the corner (u,k), in hit-count/time coordinates. Two bounding
lines at the same corner imply all intermediate slopes by a split on
the side of the corner, without divisibility restrictions.
-/

namespace LangtonsAnt.RangePower.Root.Lines

def Line (a b v n u k : Nat) := a*v+b*k ≤ b*n+a*u

def offset (a b : Nat) := max (a-b) (max (4*a-13*b) (8*a-45*b))

variable {a b c d e f v n u k K : Nat}

theorem Line.scale (h : Line a b v n u k) (r : Nat) : Line (a*r) (b*r) v n u k := by
  unfold Line at *
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_left r h

theorem Line.cancel (h : Line (a*e) (b*e) v n u k) (he : 0 < e) : Line a b v n u k := by
  unfold Line at *
  apply Nat.le_of_mul_le_mul_left _ he
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem Line.increase (h : Line a b v n u k) (hu : v ≤ u) (ha : a ≤ c) :
    Line c b v n u k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  unfold Line at *
  rw [Nat.add_mul,Nat.add_mul]
  have := Nat.mul_le_mul_left r hu
  omega

theorem Line.decrease (h : Line a b v n u k) (hu : u ≤ v) (ha : c ≤ a) :
    Line c b v n u k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  unfold Line at *
  rw [Nat.add_mul,Nat.add_mul] at h
  have := Nat.mul_le_mul_left r hu
  omega

theorem interpolate (hl : Line c d v n u k) (hr : Line e f v n u k)
    (hd : 0 < d) (hf : 0 < f) (hx : c*b ≤ a*d) (hy : a*f ≤ e*b) :
    Line a b v n u k := by
  rcases Nat.le_total v u with hv | hv
  · have h := (hl.scale b).increase hv hx
    rw [Nat.mul_comm d b] at h
    exact h.cancel hd
  · have h := (hr.scale b).decrease hv hy
    rw [Nat.mul_comm f b] at h
    exact h.cancel hf

theorem Line.apply (h : Line a b v n u k) (he : a*u ≤ b*k+K) :
    a*v ≤ b*n+K := by
  unfold Line at h
  omega

theorem offset_iff :
    offset a b ≤ K ↔ a ≤ b+K ∧ a*4 ≤ b*13+K ∧ a*8 ≤ b*45+K := by
  unfold offset
  omega

/-- Parameterized final line: the 42/5 result already gives the whole
range up to 42/5; any tighter line through (8,45) extends that range. -/
theorem upper (h₀ : v ≤ n) (h₄ : 4*v ≤ n+3) (h₈ : 8*v ≤ n+19)
    (he : 0 < f) (hl : Line e f v n 8 45) (ha : a*f ≤ e*b)
    (hb : offset a b ≤ K) : a*v ≤ b*n+K := by
  obtain ⟨h₁,h₁₃,h₄₅⟩ := offset_iff.mp hb
  by_cases hx : a ≤ b
  · exact Nat.le_trans (Nat.mul_le_mul hx h₀) (Nat.le_add_right _ _)
  by_cases hy : a ≤ 4*b
  · have hw : Line 1 1 v n 1 1 := by unfold Line;omega
    have hz : Line 4 1 v n 1 1 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply (by omega)
  by_cases hz : a ≤ 8*b
  · have hw : Line 4 1 v n 4 13 := by unfold Line;omega
    have hu : Line 8 1 v n 4 13 := by unfold Line;omega
    exact (interpolate hw hu (by decide) (by decide) (by omega) (by omega)).apply h₁₃
  have hw : Line 8 1 v n 8 45 := by unfold Line;omega
  exact (interpolate hw hl (by decide) he (by omega) ha).apply h₄₅

theorem affine_eight (ha : 5*a ≤ 42*b) (hk : offset a b ≤ K)
    (s : State) (p : Point) (n : Nat) : a*visits s n p ≤ b*n+K := by
  have h := eight_ceiling s p n
  exact upper (e:=42) (f:=5) (Patch.visits_le_length s n p) (four_ceiling s p n)
    (line_eight s p n) (by decide) (by unfold Line;omega) (by omega) hk

end LangtonsAnt.RangePower.Root.Lines
