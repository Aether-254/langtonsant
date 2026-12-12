import FlatRectangle

namespace LangtonsAnt.Oblique
open DiagonalStrip Tilt

variable {s : State} {a b W T : Nat} {B : Int}

namespace Flat

theorem locked {d c L W X Y : Int} (hd : 0 < d) (hc : 0 ≤ c)
    (hl : L - (Int.gcd (2*d) c : Int) ≤ d*(Y-1) - c*(X-2))
    (hu : d*(Y-1) - c*(X-2) < L)
    (hW : W + 13*c + (Int.gcd (2*d) c : Int) < 14*d)
    (hs : Skew s false d c L W) : Rectangle s X Y := by
  intro t hx hx'
  have hb := hs t
  simp only [level,Bool.false_eq_true,↓reduceIte] at hb
  have h₁ := Int.mul_le_mul_of_nonneg_left hx hc
  have h₂ := Int.mul_le_mul_of_nonneg_left hx' hc
  constructor
  · by_cases he : weight (run s t).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  · by_cases he : Y+13 ≤ weight (run s t).pos
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 13] at hh
      rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
      rw [Int.mul_add,Int.mul_comm c 11] at h₂
      omega
    · omega

theorem lower_east (h : Tube s 0 a b B W) (ha : 0 < a) (hs : a < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) :
    14*b ≤ W + 13*(b-a) + Nat.gcd (2*b) (b-a) := by
  let c := b-a
  have hd : 0 < (b:Int) := by omega
  have hc := Int.natCast_nonneg c
  have ht : Skew s false b c B W := by
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (b:Int)*level false (run s n).pos - (c:Int)*(run s n).pos.1 =
        linear a b (run s n).pos := by
      have hc' : (c:Int) = (b:Int)-a := by unfold c; omega
      simp only [hc',level,weight,linear,Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.sub_mul]
      omega
    rwa [hz]
  by_cases hl : 14*b ≤ W + 13*c + Nat.gcd (2*b) c
  · exact hl
  have hw : (W:Int) + 13*(c:Int) + (Int.gcd (2*b) c : Int) < 14*(b:Int) := by
    rw [show 2*(b:Int) = ((2*b : Nat):Int) by omega,Int.gcd_natCast_natCast]
    omega
  obtain ⟨A,h₀,hf'⟩ := WhiteBarrier.white_east hf
  obtain ⟨X,Y,hX,hY,hg,hu⟩ := place s A B hd hc
  have hr := locked hd hc hg hu hw ht
  obtain ⟨n,hn⟩ := hr.standard hY (by omega) (fun p hp => hf' p (by omega)) (by
    intro u
    obtain ⟨i,hi⟩ := he u
    exact ⟨i,Int.le_of_lt (hi i (Nat.le_refl _))⟩)
  exact (Test.not_standard_of_unequal h ha (by omega) (by omega)
    ⟨n,_,⟨.inl rfl,.inr rfl⟩,hn⟩).elim

end Flat

theorem Tube.flat_cost (h : Tube s T a b B W) (ha : 0 < a) (hs : a < b)
    (hf : FiniteSupport s.board) :
    14*b ≤ W + 13*(b-a) + Nat.gcd (2*b) (b-a) := by
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs' := finiteSupport_run _ hf T
  rcases (h.normalized ha (by omega)).escapes with he | hw
  · exact Flat.lower_east ht ha hs hs' he
  · apply Flat.lower_east (half_tube ht) ha hs (finiteSupport_rotate hs' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Tube.flat_width (h : Tube s T a b B W) (ha : 0 < a) (hs : a < b)
    (hf : FiniteSupport s.board) : 14*a ≤ W := by
  have hc := h.flat_cost ha hs hf
  have := Nat.gcd_le_right (2*b) (show 0 < b-a by omega)
  omega

#print axioms Tube.flat_cost
#print axioms Tube.flat_width
end LangtonsAnt.Oblique
