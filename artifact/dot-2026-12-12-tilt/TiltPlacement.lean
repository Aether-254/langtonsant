import TiltLocal

/-!
# Phase locking the diagonal barrier to a tilted strip

Use a fresh interval [X−2,X+8] of ten units of advance. In coordinates
u = advance, h = level the strip is L ≤ d*h−c*u ≤ L+W. Slide the interval
until d*(B−1)−c*(X−2) lies immediately below L, subject to B having the
required parity. The cost of that alignment is g = gcd(2d,c), not d.
-/
namespace LangtonsAnt.Oblique.Tilt

variable {s : State} {o : Bool} {d c L W X B : Int}

def Unbounded (s : State) (o : Bool) : Prop :=
  ∀ u : Int, ∃ n, u ≤ advance o (run s n).pos

def Band (s : State) (o : Bool) (d c L W : Int) : Prop :=
  ∀ n, L ≤ d * level o (run s n).pos - c * advance o (run s n).pos ∧
    d * level o (run s n).pos - c * advance o (run s n).pos ≤ L+W

theorem place (s : State) (A L : Int) (hd : 0 < d) (hc : 0 ≤ c) :
    ∃ X B : Int, A ≤ X-2 ∧ B % 2 = axisParity s ∧
      L - (Int.gcd (2*d) c : Int) ≤ d*(B-1) - c*(X-2) ∧ d*(B-1) - c*(X-2) < L := by
  obtain ⟨i,j,hj,h₁,h₂⟩ := FreshWedge.place (a := 2*d) (by omega) hc
    (L - d*(axisParity s - 1)) (-A)
  refine ⟨2-j,2*(i-1)+axisParity s,by omega,?_,?_⟩
  · unfold axisParity
    omega
  · have he : d*(2*(i-1)+axisParity s-1) - c*(2-j-2) =
        (2*d)*(i-1) + c*j + d*(axisParity s-1) := by
      rw [show 2-j-2 = -j by omega, Int.mul_neg, Int.mul_sub d _ 1,Int.mul_add,
        ← Int.mul_assoc, Int.mul_comm d 2, Int.mul_sub d (axisParity s)]
      omega
    rw [he]
    omega

theorem band_window (hd : 0 < d) (hc : 0 ≤ c)
    (hl : L - (Int.gcd (2*d) c : Int) ≤ d*(B-1) - c*(X-2))
    (hu : d*(B-1) - c*(X-2) < L)
    (hW : W + 10*c + (Int.gcd (2*d) c : Int) < 12*d)
    (hs : Band s o d c L W) : Window s o X B := by
  intro t hx hx'
  have hb := hs t
  have h₁ := Int.mul_le_mul_of_nonneg_left hx hc
  have h₂ := Int.mul_le_mul_of_nonneg_left hx' hc
  constructor
  · by_cases he : level o (run s t).pos ≤ B-1
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  · by_cases he : B+11 ≤ level o (run s t).pos
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 11] at hh
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_comm c 2] at hl
      rw [Int.mul_add, Int.mul_comm c 8] at h₂
      omega
    · omega

/-- The bound is independent of speed or periodicity. -/
theorem width (hd : 0 < d) (hc : 0 ≤ c) (hf : FiniteSupport s.board)
    (hu : Unbounded s o) (hs : Band s o d c L W) :
    12*d ≤ W + 10*c + (Int.gcd (2*d) c : Int) := by
  by_cases hw : W + 10*c + (Int.gcd (2*d) c : Int) < 12*d
  · obtain ⟨A,h₀,hf'⟩ := fresh o hf
    obtain ⟨X,B,hX,hB,hl,hg⟩ := place s A L hd hc
    have hb := local_block (band_window hd hc hl hg hw hs) hB (by omega)
      (fun p hp => hf' p (by omega))
    obtain ⟨t,ht⟩ := hu (X+8)
    have := hb t
    omega
  · omega

end LangtonsAnt.Oblique.Tilt
