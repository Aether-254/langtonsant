import VentPassage
import SummitPrice

/-!
The low half-plane ends at D and the high half-plane starts at D+2.
The two overhanging columns still need a ceiling, two levels higher.
Keep both thresholds until the slope is known.
-/
namespace LangtonsAnt.Oblique.Vent
open Twelve.Energy.Vent DiagonalStrip Tilt

def Valid : Prop :=
  ∃ n k rows target, Closed n k rows target ∧ 0 < n ∧ (rows 0).q=0 ∧
    (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

variable {s : State} {D Y L d c w : Int} {a b W T : Nat}

theorem Valid.detector (ht : Valid) (h₀ : s.pos.1 < D-5)
    (hf : ∀ p : Point, D-5 ≤ p.1 → s.board p=false) (ha : Y%2=axisParity s)
    (hl : ∀ i, (run s i).pos.1 ≤ D → Y ≤ weight (run s i).pos)
    (hc : ∀ i, D ≤ (run s i).pos.1 → weight (run s i).pos ≤ Y+16)
    (hr : ∀ i, D+2 ≤ (run s i).pos.1 → weight (run s i).pos ≤ Y+14)
    (he : EscapesEast s) : EventuallyStandard s := by
  obtain ⟨_,_,_,_,hcheck,hn,hq,hz,hw⟩ := ht
  have g : Rim s D (Y+1) := by
    refine ⟨h₀,hf,by omega,?_,?_,?_⟩
    · intro i hx hu
      exact Brink.first_low h₀ hf ha hx (fun j hj => hl j (by omega))
    · intro i hx
      have h := Brink.high (Y:=Y+2) (X:=D) (t:=i) (by omega)
        (fun p hp => hf p (by omega)) (by omega) hx
        (fun j hj => by have := hc j (by omega);omega)
      omega
    · intro i hx
      have h := Brink.high (X:=D+2) (t:=i) (by omega)
        (fun p hp => hf p (by omega)) ha hx (fun j hj => hr j (by omega))
      omega
  obtain ⟨j,hj⟩ := hcheck.embedded hn hq hz hw g he
  obtain ⟨t,h⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix h⟩

theorem Valid.width (ht : Valid) (hd : 0 < d) (hc : 0 ≤ c)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hn : ¬EventuallyStandard s)
    (hs : ∀ t, L ≤ d*weight (run s t).pos + c*(run s t).pos.1 ∧
      d*weight (run s t).pos + c*(run s t).pos.1 ≤ L+w) :
    16*d + 2*min d c ≤ w + (Int.gcd (2*d) c:Int) := by
  apply Classical.byContradiction
  intro hw
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨X,Y,hX,hY,hl,hr⟩ := Brink.position s false L A 2 hd hc
  simp only [Brink.aligned,Brink.shift,Brink.anchor,Bool.false_eq_true,ite_false,
    show X+(2:Nat)-2=X by omega,Int.mul_sub,Int.mul_one] at hl hr
  apply hn
  apply ht.detector (D:=X) (by omega) (fun p hp => hwhite p (by omega)) hY _ _ _ he
  · intro i hx
    by_cases h : weight (run s i).pos ≤ Y-1
    · have := (hs i).1
      have := Int.mul_le_mul_of_nonneg_left hx hc
      have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      rw [Int.mul_sub,Int.mul_one] at hh
      omega
    omega
  · intro i hx
    by_cases h : Y+17 ≤ weight (run s i).pos
    · have := (hs i).2
      have := Int.mul_le_mul_of_nonneg_left hx hc
      have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 17] at hh
      omega
    omega
  · intro i hx
    by_cases h : Y+15 ≤ weight (run s i).pos
    · have := (hs i).2
      have hx' := Int.mul_le_mul_of_nonneg_left hx hc
      have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm c 2] at hx'
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      omega
    omega

def Price (a b W : Nat) : Prop :=
  16*b + 2*min b (a-b) ≤ W + Nat.gcd (2*b) (a-b)

private theorem east (ht : Valid) (h : Tube s 0 a b L W)
    (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    Price a b W := by
  let c := a-b
  have heq (p : Point) : linear a b p = (b:Int)*weight p + (c:Int)*p.1 := by
    have hc : (c:Int)=(a:Int)-b := by unfold c;omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have hs (i : Nat) : L ≤ (b:Int)*weight (run s i).pos + (c:Int)*(run s i).pos.1 ∧
      (b:Int)*weight (run s i).pos + (c:Int)*(run s i).pos.1 ≤ L+W := by
    rw [←heq]
    exact h i (Nat.zero_le _)
  have hw := ht.width (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal h (by omega) hb (by omega)) hs
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hw
  change 16*b+2*min b c ≤ W+Nat.gcd (2*b) c
  omega

theorem price (ht : Valid) (h : Tube s T a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Price a b W := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact east ht h₀ hb hab hf' he
  · apply east ht (half_tube h₀) hb hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

#print axioms Valid.detector
#print axioms Valid.width
#print axioms price
end LangtonsAnt.Oblique.Vent
