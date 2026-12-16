import LedgePassage
import BrinkTrim
import RampPrice
import CrownIsolation

/-!
With no western filter on the first two cuts the raw floor starts at
X-4. The raw roof is needed only through X+12. Their distance is 16,
which cancels the entire slope penalty on the shallow side.
-/
namespace LangtonsAnt.Oblique.Ledge
open Tilt DiagonalStrip Twelve.Energy.Ledge

def Valid : Prop :=
  ∃ n k rows target, Closed n k rows target ∧ 0 < n ∧ (rows 0).q=12 ∧
    (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

variable {s : State} {d c L w : Int} {a b W T : Nat}

theorem Valid.detector (ht : Valid) {X Y : Int}
    (h0 : s.pos.1 < X-4) (hf : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : Y%2 = axisParity s)
    (hl : ∀ i, X-4 ≤ (run s i).pos.1 → Y ≤ weight (run s i).pos)
    (hr : ∀ i, X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+12 → weight (run s i).pos ≤ Y+14)
    (he : EscapesEast s) : EventuallyStandard s := by
  obtain ⟨_,_,rows,_,hcheck,hn,hq,hz,hw⟩ := ht
  have hp : phase (rows 0) = 0 := by rw [phase,hq]
  have hg : Zone s (X-3) X (Y+1) (unpack (rows 0)).q := by
    refine ⟨h0,hf,by omega,by omega,?_,?_⟩
    · intro i hx
      exact Ramp.floor (o:=false) (X:=X-2) ha
        (show s.pos.1 < X-2-2 by omega) (fun p h => hf p (by
          change X-2-2 ≤ p.1 at h;omega))
        (fun j h => hl j (by change X-2-2 ≤ (run s j).pos.1 at h;omega)) i
        (show X-2-1 ≤ (run s i).pos.1 by omega)
    · intro i hx hu
      have hh : (unpack (rows 0)).q = 12 := by change (rows 0).q % 65536 = 12;rw [hq]
      have := Brink.high (X:=X) (by omega) (fun p h => hf p (by omega)) ha hx
        (fun j h => hr j (by omega) (by omega))
      omega
  obtain ⟨j,hj⟩ := hcheck.embedded hn hp hz hw hg he
  obtain ⟨t,ht⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix ht⟩

theorem Valid.width (ht : Valid) (hd : 0 < d) (hc : 0 < c)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hn : ¬EventuallyStandard s)
    (hs : Band s false d c L w) : 16*d ≤ w+16*c+(Int.gcd (2*d) c:Int) := by
  apply Classical.byContradiction
  intro hw
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨U,Y,hX,hY,hl,hr⟩ := place s A L hd (Int.le_of_lt hc)
  apply hn
  apply ht.detector (X:=U+2) (by omega) (fun p hp => hwhite p (by omega)) hY _ _ he
  · intro i hx
    have hb : L ≤ d*weight (run s i).pos - c*(run s i).pos.1 := (hs i).1
    have hx' := Int.mul_le_mul_of_nonneg_left
      (show U-2 ≤ (run s i).pos.1 by omega) (Int.le_of_lt hc)
    by_cases hv : weight (run s i).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt hd)
      omega
    · omega
  · intro i _ hx
    have hb : d*weight (run s i).pos - c*(run s i).pos.1 ≤ L+w := (hs i).2
    by_cases hv : Y+15 ≤ weight (run s i).pos
    · have hh := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt hd)
      have hh' := Int.mul_le_mul_of_nonneg_left
        (show (run s i).pos.1 ≤ U-2+16 by omega) (Int.le_of_lt hc)
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      rw [Int.mul_add,Int.mul_comm c 16] at hh'
      rw [Int.mul_sub d Y 1,Int.mul_one] at hl
      omega
    · omega

def Price (a b W : Nat) := 16*a ≤ W+Nat.gcd (2*a) (b-a)

private theorem east (ht : Valid) (h : Tube s 0 a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  have hs : Band s false b (b-a:Nat) L W := by
    intro i
    have hh := h i (Nat.zero_le _)
    have hc : ((b-a:Nat):Int) = (b:Int)-a := by omega
    have hv : (b:Int)*weight (run s i).pos - ((b-a:Nat):Int)*(run s i).pos.1 =
        linear a b (run s i).pos := by
      simp only [weight,linear,hc,Int.mul_add,Int.sub_mul]
      omega
    change L ≤ (b:Int)*weight (run s i).pos - ((b-a:Nat):Int)*(run s i).pos.1 ∧
      (b:Int)*weight (run s i).pos - ((b-a:Nat):Int)*(run s i).pos.1 ≤ L+W
    rw [hv]
    exact hh
  have hv := ht.width (by omega) (by omega) hf he
    (Test.not_standard_of_unequal h ha (by omega) (by omega)) hs
  have hg : Nat.gcd (2*b) (b-a) = Nat.gcd (2*a) (b-a) := by
    simpa only [show a+(b-a)=b by omega] using CrownIsolation.normalize a (b-a)
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast,hg] at hv
  unfold Price
  omega

theorem price (ht : Valid) (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Price a b W := by
  have h₀ : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha (by omega)).escapes with he | hw
  · exact east ht h₀ ha hab hf' he
  · apply east ht (half_tube h₀) ha hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem shallow (hi : Price a b W) (ho : Ramp.Bounds a b W) (hab : a < b) :
    63*a ≤ 4*W ∧ (4*W ≤ 63*a → ∃ m, 0<m ∧ a=4*m ∧ b=5*m ∧ W=63*m) := by
  have := Nat.gcd_le_right (2*a) (show 0 < b-a by omega)
  have hg : Nat.gcd (2*b) (b-a) = Nat.gcd (2*a) (b-a) := by
    simpa only [show a+(b-a)=b by omega] using CrownIsolation.normalize a (b-a)
  unfold Price at hi
  unfold Ramp.Bounds delta at ho
  rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at ho
  change 14*b ≤ W+6*(b-a)+Nat.gcd (2*b) (b-a) ∨
    16*b ≤ W+13*(b-a)+Nat.gcd (2*b) (b-a) at ho
  rw [hg] at ho
  exact ⟨by omega,fun _ => ⟨b-a,by omega,by omega,by omega,by omega⟩⟩

#print axioms Valid.width
#print axioms price
#print axioms shallow
end LangtonsAnt.Oblique.Ledge
