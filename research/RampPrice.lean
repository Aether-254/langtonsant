import RampGeometry

namespace LangtonsAnt.Oblique.Ramp
open Tilt DiagonalStrip WidthTen

variable {D E : Row → Prop} {s : State} {a b W T : Nat} {L : Int}

/-- The raw disjunction retains the alignment gcd, which matters even
when the two slopes have a large common factor. -/
def Price (p : Profile) (d c W : Nat) : Prop :=
  14*d ≤ W + (p.lip+2)*c + Nat.gcd (2*d) c ∨
  16*d ≤ W + (p.reach+3)*c + Nat.gcd (2*d) c

def west : Profile := ⟨false, 4, 10⟩

/-- After computing the two views, both profiles have exactly the same cost. -/
def Bounds (a b W : Nat) : Prop :=
  Price west (max a b) (delta a b) W

private theorem price {p : Profile} {d c : Nat} (hr : Table p D) (hp : 2 ≤ p.lip)
    (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board) (he : EscapesEast (view p.dark s))
    (hs : Band s p.dark d c L W) : Price p d c W := by
  have hw := hr.width hp (by omega) (by omega) hf he hs
  rw [show 2*(d:Int)=((2*d:Nat):Int) by omega,Int.gcd_natCast_natCast] at hw
  unfold Price
  rw [←Int.ofNat_le,←Int.ofNat_le]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] using hw

theorem escapes_south (h : Tube s 0 a b L W) (ha : 0 < a) (he : EscapesEast s) :
    EscapesEast (view true s) := by
  intro u
  obtain ⟨N,hN⟩ := he (max 0 (L + W + (b:Int)*u))
  refine ⟨N,fun t ht => ?_⟩
  have hl := hN t ht
  rw [view_run,view_x]
  change u < -(run s t).pos.2
  by_cases hy : -u ≤ (run s t).pos.2
  · have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (a:Int) by omega)
      (show 0 ≤ (run s t).pos.1 by omega)
    have hv := Int.mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg b)
    rw [Int.one_mul] at hx
    rw [Int.mul_neg] at hv
    have hh := (h t (Nat.zero_le _)).2
    unfold linear at hh
    omega
  · omega

private theorem falling_east (ht : Table south E)
    (h : Tube s 0 a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Bounds a b W := by
  unfold Bounds delta
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
  change Price south a (a-b) W
  apply price (L:=-L-W) ht (by decide) (by omega) (by omega) hf (escapes_south h (by omega) he)
  intro n
  have hh := h n (Nat.zero_le _)
  have hz : (a:Int)*level true (run s n).pos - ((a-b:Nat):Int)*advance true (run s n).pos =
      -linear a b (run s n).pos := by
    have hc : ((a-b:Nat):Int) = (a:Int)-b := by omega
    simp only [hc,level,advance,weight,linear,↓reduceIte,Int.mul_neg,Int.mul_add,Int.sub_mul]
    omega
  change -L-W ≤ (a:Int)*level true (run s n).pos - ((a-b:Nat):Int)*advance true (run s n).pos ∧
    (a:Int)*level true (run s n).pos - ((a-b:Nat):Int)*advance true (run s n).pos ≤ -L-W+W
  rw [hz]
  omega

private theorem bounds_east (hr : Table west D) (ht : Table south E)
    (h : Tube s 0 a b L W) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Bounds a b W := by
  by_cases hab : a < b
  · unfold Bounds delta
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    apply price (L:=L) hr (by decide) hb (by omega) hf he
    intro t
    have hz : (b:Int)*weight (run s t).pos - ((b-a:Nat):Int)*(run s t).pos.1 =
        linear a b (run s t).pos := by
      have hc : ((b-a:Nat):Int) = (b:Int)-a := by omega
      simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
      omega
    change L ≤ (b:Int)*weight (run s t).pos - ((b-a:Nat):Int)*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos - ((b-a:Nat):Int)*(run s t).pos.1 ≤ L+W
    rw [hz]
    exact h t (Nat.zero_le _)
  · exact falling_east ht h hb (by omega) hf he

private theorem of_east (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (he : ∀ {s : State} {L : Int}, Tube s 0 a b L W →
      FiniteSupport s.board → EscapesEast s → Bounds a b W)
    (hf : FiniteSupport s.board) : Bounds a b W := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with hx | hw
  · exact he h₀ hf' hx
  · apply he (half_tube h₀) (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem falling (ht : Table south E)
    (h : Tube s T a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Bounds a b W :=
  of_east h (by omega) hb (fun h' => falling_east ht h' hb hab) hf

theorem bounds (hr : Table west D) (ht : Table south E)
    (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) : Bounds a b W :=
  of_east h ha hb (fun h' => bounds_east hr ht h' hb hn) hf

#print axioms falling
#print axioms bounds
end LangtonsAnt.Oblique.Ramp
