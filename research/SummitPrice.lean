import BrinkPrice

/-!
Place the two raw half-planes independently. On a rising strip the
lower half-plane starts at U and the upper one ends at U+k. On a
falling strip the lower one ends at U and the upper one starts at U+k:
the latter are allowed to be disjoint. The sign of the cost reverses.
-/
namespace LangtonsAnt.Oblique.Summit
open DiagonalStrip Tilt Brink

def Cut (up : Bool) (k : Nat) : Prop :=
  ∀ {s : State} {U Y : Int}, s.pos.1 < U-6 →
    (∀ p : Point, U-6 ≤ p.1 → s.board p=false) → Y%2=axisParity s →
    (∀ i, (if up then U ≤ (run s i).pos.1 else (run s i).pos.1 ≤ U) →
      Y ≤ weight (run s i).pos) →
    (∀ i, (if up then (run s i).pos.1 ≤ U+k else U+k ≤ (run s i).pos.1) →
      weight (run s i).pos ≤ Y+14) →
    EscapesEast s → EventuallyStandard s

variable {s : State} {up : Bool} {k a b T W : Nat} {d c L w : Int}

theorem Cut.width (ht : Cut up k) (hd : 0 < d) (hc : 0 ≤ c)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hn : ¬EventuallyStandard s)
    (hs : ∀ t, L ≤ d*weight (run s t).pos + Brink.shift up c*(run s t).pos.1 ∧
      d*weight (run s t).pos + Brink.shift up c*(run s t).pos.1 ≤ L+w) :
    16*d + Brink.shift up c*k ≤ w + (Int.gcd (2*d) c:Int) := by
  apply Classical.byContradiction
  intro hw
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨X,Y,hX,hY,hl,hr⟩ := position s up L (A+7) 2 hd hc
  let U := anchor up X 2
  have hU : A ≤ U-6 := by
    simp only [U,anchor]
    split <;> omega
  change L - _ ≤ d*(Y-1) + Brink.shift up c*U at hl
  change d*(Y-1) + Brink.shift up c*U < L at hr
  apply hn
  apply ht (U:=U) (by omega) (fun p hp => hwhite p (by omega)) hY _ _ he
  · intro i hx
    have hb := (hs i).1
    by_cases h : weight (run s i).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      have hh' : Brink.shift up c*(run s i).pos.1 ≤ Brink.shift up c*U := by
        cases up
        · exact Int.mul_le_mul_of_nonneg_left hx hc
        · simp only [Brink.shift,ite_true,Int.neg_mul]
          exact Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hx hc)
      omega
    · omega
  · intro i hx
    have hb := (hs i).2
    by_cases h : Y+15 ≤ weight (run s i).pos
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      have hh' : Brink.shift up c*(U+k) ≤ Brink.shift up c*(run s i).pos.1 := by
        cases up
        · exact Int.mul_le_mul_of_nonneg_left hx hc
        · simp only [Brink.shift,ite_true,Int.neg_mul]
          exact Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hx hc)
      rw [Int.mul_add] at hh'
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      rw [Int.mul_sub,Int.mul_one] at hl
      omega
    · omega

private theorem Cut.east (ht : Cut up k) (h : Tube s 0 a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hu : up = decide (a < b))
    (hf : FiniteSupport s.board) (he : EscapesEast s) :
    16*(b:Int) + Brink.shift up (delta a b) * k ≤ (W:Int) + Nat.gcd (2*b) (delta a b) := by
  let c := delta a b
  have heq (p : Point) : linear a b p = (b:Int)*weight p + Brink.shift up c*p.1 := by
    have hc : Brink.shift up c = (a:Int)-b := by
      unfold Brink.shift c delta
      simp only [hu,decide_eq_true_eq]
      split <;> omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have hs (t : Nat) : L ≤ (b:Int)*weight (run s t).pos + Brink.shift up c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos + Brink.shift up c*(run s t).pos.1 ≤ L+W := by
    rw [←heq]
    exact h t (Nat.zero_le _)
  have hv := ht.width (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal h ha hb hn) hs
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
  exact hv

theorem Cut.price (ht : Cut up k) (h : Tube s T a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hu : up = decide (a < b))
    (hf : FiniteSupport s.board) :
    16*(b:Int) + Brink.shift up (delta a b) * k ≤ (W:Int) + Nat.gcd (2*b) (delta a b) := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact ht.east h₀ ha hb hn hu hf' he
  · apply ht.east (half_tube h₀) ha hb hn hu (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Cut.rising (ht : Cut true k) (h : Tube s T a b L W)
    (ha : 0 < a) (hab : a < b) (hf : FiniteSupport s.board) :
    16*b ≤ W + k*(b-a) + Nat.gcd (2*a) (b-a) := by
  have hp := ht.price h ha (by omega) (by omega) (decide_eq_true hab).symm hf
  have hg : Nat.gcd (2*b) (b-a) = Nat.gcd (2*a) (b-a) := by
    have hv (x : Nat) : Nat.gcd (2*(a+x)) x = Nat.gcd (2*a) x := by
      rw [Nat.mul_add,Nat.gcd_add_mul_right_left]
    simpa only [show a+(b-a)=b by omega] using hv (b-a)
  rw [show delta a b=b-a by unfold delta;omega,hg] at hp
  simp only [Brink.shift,ite_true,Int.neg_mul] at hp
  rw [Nat.mul_comm k,←Int.ofNat_le]
  simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
  omega

theorem Cut.falling (ht : Cut false k) (h : Tube s T a b L W)
    (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) :
    16*b + k*(a-b) ≤ W + Nat.gcd (2*b) (a-b) := by
  have hp := ht.price h (by omega) hb (by omega) (decide_eq_false (by omega)).symm hf
  rw [show delta a b=a-b by unfold delta;omega] at hp
  rw [Nat.mul_comm k,←Int.ofNat_le]
  simpa only [Brink.shift,Bool.false_eq_true,ite_false,Int.natCast_add,Int.natCast_mul,
    Int.cast_ofNat_Int] using hp

#print axioms Cut.rising
#print axioms Cut.falling
end LangtonsAnt.Oblique.Summit
