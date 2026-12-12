import ShallowTop

/-! Eastward crossing geometry for either sign of the tilt. -/
namespace LangtonsAnt.Oblique.Tilt
open DiagonalStrip

variable {s : State} {B L W d c : Int} {o : Bool}

def Skew (s : State) (o : Bool) (d c L W : Int) :=
  ∀ t, L ≤ d * level o (run s t).pos - c * (run s t).pos.1 ∧
    d * level o (run s t).pos - c * (run s t).pos.1 ≤ L+W

theorem skew_standard (det : EastDetector) (hf : FiniteSupport s.board)
    (he : EscapesEast s) (hd : 0 < d) (hc : 0 ≤ c)
    (hs : Skew s o d c L W)
    (hw : W + 14*c + (Int.gcd (2*d) c : Int) < 14*d) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨A,h₀,hf'⟩ := WhiteBarrier.white_east hf
  obtain ⟨X,Y,hX,hY,hg,hl⟩ := place s A L hd hc
  let S := X-2
  have hband (n : Nat) (hx : S ≤ (run s n).pos.1) (hx' : (run s n).pos.1 ≤ S+14) :
      Y ≤ level o (run s n).pos ∧ level o (run s n).pos ≤ Y+12 := by
    have hb := hs n
    have h₁ := Int.mul_le_mul_of_nonneg_left hx hc
    have h₂ := Int.mul_le_mul_of_nonneg_left hx' hc
    rw [Int.mul_add, Int.mul_comm c 14] at h₂
    change L - (Int.gcd (2*d) c : Int) ≤ d*(Y-1) - c*S at hg
    change d*(Y-1) - c*S < L at hl
    constructor
    · by_cases hy : level o (run s n).pos ≤ Y-1
      · have := Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt hd)
        omega
      · omega
    · by_cases hy : Y+13 ≤ level o (run s n).pos
      · have hh := Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt hd)
        rw [Int.mul_add,Int.mul_comm d 13] at hh
        rw [Int.mul_sub,Int.mul_one] at hg
        omega
      · omega
  let B := if o then -Y-12 else Y
  have hp : B%2 = axisParity s := by unfold B; split <;> omega
  refine aligned det (S := S) (by unfold S; omega) (fun p hp => hf' p (by unfold S at hp; omega))
    hp ?_ ?_
  · intro t ht ht'
    have hy := hband t ht ht'
    cases o <;> simp only [B,level,Bool.false_eq_true,↓reduceIte] at hy ⊢ <;> omega
  · intro x
    obtain ⟨N,hN⟩ := he x
    exact ⟨N,Int.le_of_lt (hN N (by omega))⟩

def EastLower (a b W : Nat) :=
  14 * b ≤ W + 14 * delta a b + Nat.gcd (2*b) (delta a b)

theorem east_lower {a b w : Nat} (det : EastDetector) (h : Tube s 0 a b B w)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : EastLower a b w := by
  let c := delta a b
  have hd : 0 < (b:Int) := by omega
  have hc := Int.natCast_nonneg c
  by_cases hl : EastLower a b w
  · exact hl
  have hw : (w:Int) + 14*(c:Int) + (Int.gcd (2*b) c : Int) < 14*(b:Int) := by
    rw [show 2*(b:Int) = ((2*b : Nat):Int) by omega, Int.gcd_natCast_natCast]
    change ¬ 14*b ≤ w + 14*c + Nat.gcd (2*b) c at hl
    omega
  suffices hs : ∃ T, StandardHighwayFrom s T (2,-2) from
    (Test.not_standard_of_unequal h ha hb hn (by
      obtain ⟨T,hT⟩ := hs
      exact ⟨T,_,⟨.inl rfl,.inr rfl⟩,hT⟩)).elim
  by_cases hle : a ≤ b
  · apply skew_standard (L := B) (o := false) det hf he hd hc _ hw
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (b:Int)*level false (run s n).pos - (c:Int)*(run s n).pos.1 =
        linear a b (run s n).pos := by
      have hc' : (c:Int) = (b:Int)-a := by unfold c delta; omega
      simp only [hc',level,weight,linear,Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.sub_mul]
      omega
    rwa [hz]
  · apply skew_standard (L := -B-w) (o := true) det hf he hd hc _ hw
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (b:Int)*level true (run s n).pos - (c:Int)*(run s n).pos.1 =
        -linear a b (run s n).pos := by
      have hc' : (c:Int) = (a:Int)-b := by unfold c delta; omega
      simp only [hc',level,weight,linear,↓reduceIte,Int.mul_neg,Int.mul_add,Int.sub_mul]
      omega
    rw [hz]
    omega

theorem east_bound {a b w T : Nat} (det : EastDetector) (h : Tube s T a b B w)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    EastLower a b w := by
  have ht : Tube (run s T) 0 a b B w := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact east_lower det ht ha hb hn hs he
  · apply east_lower det (half_tube ht) ha hb hn (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

end LangtonsAnt.Oblique.Tilt
