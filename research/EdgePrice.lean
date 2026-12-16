import EdgeTrim
import BrinkPrice

/-!
If the aligned strip were too narrow, a fixed transverse window would
persist across too many consecutive columns. The combinatorics enter
only through the seven verified entry bounds.
-/
namespace LangtonsAnt.Oblique
open DiagonalStrip Tilt

namespace Flow

variable {s : State} {a b W T : Nat} {L : Int}

def PriceFor (rate : Nat → Nat) (a b W : Nat) : Prop :=
  18*b ≤ W + (reachFor rate) * delta a b + Nat.gcd (2*b) (delta a b)

variable {rate : Nat → Nat}

private theorem east (bud : Controls rate) (h : Tube s 0 a b L W) (hb : 0<b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : PriceFor rate a b W := by
  let u := decide (a<b)
  let c := delta a b
  let d : Int := b
  let R : Int := (reachFor rate)
  have hd : 0 < d := by unfold d;omega
  have hc : 0 ≤ (c:Int) := Int.natCast_nonneg c
  have hR : 0 ≤ R := Int.natCast_nonneg _
  have heq (p : Point) : linear a b p = d*weight p + Brink.shift u c*p.1 := by
    have hv : Brink.shift u c = (a:Int)-b := by
      unfold Brink.shift u c delta
      simp only [decide_eq_true_eq]
      split <;> omega
    simp only [linear,d,weight,hv,Int.mul_add,Int.sub_mul]
    omega
  have hs (i : Nat) : L ≤ d*weight (run s i).pos + Brink.shift u c*(run s i).pos.1 ∧
      d*weight (run s i).pos + Brink.shift u c*(run s i).pos.1 ≤ L+W := by
    rw [←heq]
    exact h i (Nat.zero_le _)
  suffices 18*d ≤ (W:Int) + R*c + (Int.gcd (2*d) c:Int) by
    unfold d R at this
    rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at this
    change 18*b ≤ W + (reachFor rate)*c + Nat.gcd (2*b) c
    rw [←Int.ofNat_le]
    simpa only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] using this
  apply Classical.byContradiction
  intro hw
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨X,Y,hx,ha,hl,hr⟩ := Brink.position s u L (A+R+1) 2 hd hc
  let D := Brink.anchor u X 2
  let U := if u then D else D-R
  have hu : A ≤ U := by
    simp only [U,D,Brink.anchor]
    split <;> omega
  change L-_ ≤ d*(Y-1) + Brink.shift u c*D at hl
  change d*(Y-1) + Brink.shift u c*D < L at hr
  rw [Int.mul_sub,Int.mul_one] at hl hr
  have wf (p : Point) (hp : U ≤ p.1) := hwhite p (by omega)
  have w : Window s U (U+R) Y 16 := by
    refine ⟨by omega,fun p hp _ => wf p hp,?_⟩
    intro i hx hx'
    have lohi : Brink.shift u c*D - R*c ≤ Brink.shift u c*(run s i).pos.1 ∧
        Brink.shift u c*(run s i).pos.1 ≤ Brink.shift u c*D := by
      have h₁ := Int.mul_le_mul_of_nonneg_left hx hc
      have h₂ := Int.mul_le_mul_of_nonneg_left hx' hc
      simp only [Int.mul_add,Int.mul_comm (c:Int) R] at h₂
      unfold U at h₁ h₂
      unfold Brink.shift
      split
      · rename_i ht
        simp only [ht,ite_true,Int.neg_mul] at h₁ h₂ ⊢
        omega
      · rename_i ht
        simp only [ht,Bool.false_eq_true,ite_false,Int.mul_sub,Int.mul_comm (c:Int) R] at h₁ h₂
        omega
    have := hs i
    constructor
    · by_cases h : weight (run s i).pos ≤ Y-1
      · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
        rw [Int.mul_sub,Int.mul_one] at hh
        omega
      omega
    · by_cases h : Y+17 ≤ weight (run s i).pos
      · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
        rw [Int.mul_add,Int.mul_comm d 17] at hh
        omega
      omega
  exact (Int.lt_irrefl _ (w.short_for bud ha wf he h hn))

theorem price_for (bud : Controls rate) (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) : PriceFor rate a b W := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact east bud h₀ hb hn hf' he
  · apply east bud (half_tube h₀) hb hn (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

def Price := PriceFor costAt

theorem price (bud : Budgets) (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) : Price a b W :=
  price_for bud.controls h ha hb hn hf

end Flow

#print axioms Flow.price
end LangtonsAnt.Oblique
