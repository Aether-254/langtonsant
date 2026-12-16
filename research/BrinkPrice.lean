import BrinkTrim
import TiltTests

/-!
On a rising strip protect the roof only through X+11 and the floor
from X-6 onwards. On a falling strip protect the floor only through
X+1 and the roof from X onwards. Both prices reduce to 16e <= W+c+g.
-/
namespace LangtonsAnt.Oblique.Brink
open Twelve.Energy.Brink Tilt DiagonalStrip

def Valid (upper : Bool) (q : Nat) : Prop :=
  ∃ n k rows target, Closed upper n k rows target ∧ 0 < n ∧
    (rows 0).q=q ∧ (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

variable {s : State} {X Y L w d c : Int} {a b W T : Nat} {upper : Bool} {q : Nat}

theorem Valid.detector (h : Valid upper q) (h0 : s.pos.1 < X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p=false) (ha : Y%2 = axisParity s)
    (hl : ∀ i, X-6 ≤ (run s i).pos.1 → (upper = true ∨ (run s i).pos.1 ≤ X+q-2) →
      Y ≤ weight (run s i).pos)
    (hr : ∀ i, X ≤ (run s i).pos.1 → (upper = false ∨ (run s i).pos.1 ≤ X+q) →
      weight (run s i).pos ≤ Y+14) (he : EscapesEast s) : EventuallyStandard s := by
  obtain ⟨_,_,rows,_,hcheck,hn,hq,hz,hw⟩ := h
  have hg := boundary h0 hf ha hl hr
  rw [←hq] at hg
  obtain ⟨j,hj⟩ := hcheck.embedded hn hz hw (by omega) (fun p hp => hf p (by omega)) (by omega) hg he
  obtain ⟨t,ht⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix ht⟩

def shift (upper : Bool) (c : Int) := if upper then -c else c
def anchor (upper : Bool) (X : Int) (q : Nat) := if upper then X-6 else X+q-2
def loss (upper : Bool) (q : Nat) : Int := if upper then (q:Int)+6 else (q:Int)-2
def aligned (upper : Bool) (d c X Y : Int) (q : Nat) :=
  d*(Y-1) + shift upper c * anchor upper X q

theorem position (s : State) (upper : Bool) (L A : Int) (q : Nat)
    (hd : 0 < d) (hc : 0 ≤ c) :
    ∃ X Y, A ≤ X-5 ∧ Y%2 = axisParity s ∧
      L-(Int.gcd (2*d) c:Int) ≤ aligned upper d c X Y q ∧ aligned upper d c X Y q < L := by
  cases upper
  · obtain ⟨U,V,hu,hv,hl,hr⟩ :=
      place s (A+q+5) (-L+(Int.gcd (2*d) c : Int)+1) hd hc
    refine ⟨U-q,2-V,by omega,by omega,?_⟩
    rw [show aligned false d c (U-q) (2-V) q = -(d*(V-1)-c*(U-2)) by
      simp only [aligned,shift,anchor,Int.mul_neg,Bool.false_eq_true,ite_false,
        show U-(q:Int)+q-2=U-2 by omega,show 2-V-1= -(V-1) by omega]; omega]
    omega
  · obtain ⟨U,V,hu,hv,hl,hr⟩ := place s A L hd hc
    refine ⟨U+4,V,by omega,hv,?_⟩
    rw [show aligned true d c (U+4) V q = d*(V-1)-c*(U-2) by
      simp only [aligned,shift,anchor,Int.neg_mul,ite_true,show U+4-6=U-2 by omega]; omega]
    exact ⟨hl,hr⟩

theorem Valid.width (ht : Valid upper q) (hd : 0 < d) (hc : 0 ≤ c)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hn : ¬EventuallyStandard s)
    (hs : ∀ t, L ≤ d*weight (run s t).pos + shift upper c*(run s t).pos.1 ∧
      d*weight (run s t).pos + shift upper c*(run s t).pos.1 ≤ L+w) :
    16*d ≤ w + loss upper q*c + (Int.gcd (2*d) c:Int) := by
  apply Classical.byContradiction
  intro hw
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨X,Y,hX,hY,hl,hr⟩ := position s upper L A q hd hc
  apply hn
  apply ht.detector (X:=X) (by omega) (fun p hp => hwhite p (by omega)) hY _ _ he
  · intro i hx hx'
    have hb := (hs i).1
    by_cases h : weight (run s i).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      have hh' : shift upper c*(run s i).pos.1 ≤ shift upper c*anchor upper X q := by
        cases upper
        · exact Int.mul_le_mul_of_nonneg_left (hx'.resolve_left (by decide)) hc
        · simp only [shift,anchor,↓reduceIte,Int.neg_mul]
          have := Int.mul_le_mul_of_nonneg_left hx hc
          omega
      unfold aligned at hr
      omega
    · omega
  · intro i hx hx'
    have hb := (hs i).2
    by_cases h : Y+15 ≤ weight (run s i).pos
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
      have hh' : shift upper c*anchor upper X q ≤
          shift upper c*(run s i).pos.1 + loss upper q*c := by
        cases upper
        · have := Int.mul_le_mul_of_nonneg_left hx hc
          simp only [shift,anchor,loss,Bool.false_eq_true,ite_false,
            Int.mul_sub,Int.mul_add,Int.sub_mul,Int.mul_comm c (q:Int),Int.mul_comm c 2]
          omega
        · have := Int.mul_le_mul_of_nonneg_left (hx'.resolve_left (by decide)) hc
          rw [Int.mul_add,Int.mul_comm c (q:Int)] at this
          simp only [shift,anchor,loss,ite_true,Int.neg_mul,Int.mul_sub,
            Int.mul_comm c 6,Int.add_mul]
          omega
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      unfold aligned at hl
      rw [Int.mul_sub,Int.mul_one] at hl
      omega
    · omega

def Price (a b W : Nat) : Prop :=
  16*min a b ≤ W + delta a b + Nat.gcd (2*min a b) (delta a b)

private theorem east (lo : Valid false 3) (hi : Valid true 11)
    (h : Tube s 0 a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  let c := delta a b
  let u := decide (a < b)
  have ht : Valid u (if u then 11 else 3) := by cases u; exact lo; exact hi
  have heq (p : Point) : linear a b p = (b:Int)*weight p + shift u c*p.1 := by
    have hc : shift u c = (a:Int)-b := by
      unfold shift u c delta
      simp only [decide_eq_true_eq]
      split <;> omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have hs (t : Nat) : L ≤ (b:Int)*weight (run s t).pos + shift u c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos + shift u c*(run s t).pos.1 ≤ L+W := by
    rw [←heq]
    exact h t (Nat.zero_le _)
  have hv := ht.width (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal h ha hb hn) hs
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
  unfold Price
  change 16*min a b ≤ W + c + Nat.gcd (2*min a b) c
  by_cases hab : a < b
  · have hc : a+c=b := by unfold c delta;omega
    have hg : Nat.gcd (2*b) c = Nat.gcd (2*a) c := by
      rw [←hc,Nat.mul_add,Nat.gcd_add_mul_right_left]
    simp only [u,decide_eq_true hab,loss,ite_true,hg] at hv
    rw [Nat.min_eq_left (by omega)]
    change 16*(b:Int) ≤ (W:Int)+17*c+(Nat.gcd (2*a) c:Int) at hv
    omega
  · have hu : u = false := decide_eq_false hab
    rw [hu] at hv
    change 16*(b:Int) ≤ (W:Int)+1*c+(Nat.gcd (2*b) c:Int) at hv
    rw [Nat.min_eq_right (by omega)]
    omega

theorem price (lo : Valid false 3) (hi : Valid true 11)
    (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) : Price a b W := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact east lo hi h₀ ha hb hn hf' he
  · apply east lo hi (half_tube h₀) ha hb hn (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi' => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi'
    omega

theorem Price.linear (hp : Price a b W) (hn : a ≠ b) :
    16*min a b ≤ W + 2*delta a b := by
  have := Nat.gcd_le_right (2*min a b) (show 0 < delta a b by unfold delta;omega)
  unfold Price at hp
  omega

#print axioms Valid.width
#print axioms price
end LangtonsAnt.Oblique.Brink
