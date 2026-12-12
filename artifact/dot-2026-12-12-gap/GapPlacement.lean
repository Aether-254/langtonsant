import GapDetector

/-! Align the low and high forbidden corners of an asymmetric window
to a positive normal. Only the difference c between coefficients
incurs a per-column penalty. The detector always faces east, even when
the steeper coefficient is on x. -/

namespace LangtonsAnt.Oblique.Gap
open Tilt DiagonalStrip

variable {s : State} {X Y L W b c : Int} {q : Bool}

def shift (q : Bool) (c : Int) := if q then -c else c
def anchor (q : Bool) (X : Int) := if q then X-6 else X+11
def loss (q : Bool) : Int := if q then 23 else 11

def aligned (q : Bool) (b c X Y : Int) := b*(Y-1) + shift q c * anchor q X

theorem position (s : State) (q : Bool) (L A : Int) (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ X Y, A ≤ X-5 ∧ Y%2 = axisParity s ∧
      L - (Int.gcd (2*b) c : Int) ≤ aligned q b c X Y ∧ aligned q b c X Y < L := by
  cases q with
  | true =>
    obtain ⟨U,V,hu,hv,hl,hr⟩ := place s A L hb hc
    refine ⟨U+4,V,by omega,hv,?_⟩
    rw [show aligned true b c (U+4) V = b*(V-1)-c*(U-2) by
      simp only [aligned,shift,anchor,Int.neg_mul,↓reduceIte,show U+4-6=U-2 by omega]; omega]
    exact ⟨hl,hr⟩
  | false =>
    obtain ⟨U,V,hu,hv,hl,hr⟩ :=
      place s (A+16) (-L+(Int.gcd (2*b) c : Int)+1) hb hc
    refine ⟨U-13,2-V,by omega,by omega,?_⟩
    rw [show aligned false b c (U-13) (2-V) = -(b*(V-1)-c*(U-2)) by
      simp only [aligned,shift,anchor,Int.mul_neg,Bool.false_eq_true,↓reduceIte,
        show U-13+11=U-2 by omega,show 2-V-1= -(V-1) by omega]; omega]
    omega

theorem locked (hb : 0 < b) (hc : 0 ≤ c)
    (hl : L - (Int.gcd (2*b) c : Int) ≤ aligned q b c X Y)
    (hr : aligned q b c X Y < L)
    (hw : W + loss q*c + (Int.gcd (2*b) c : Int) < 16*b)
    {p : Point}
    (hp : L ≤ b*weight p + shift q c*p.1 ∧ b*weight p + shift q c*p.1 ≤ L+W) :
    (X-6 ≤ p.1 → p.1 ≤ X+11 → Y ≤ weight p) ∧
    (X ≤ p.1 → p.1 ≤ X+17 → weight p ≤ Y+14) := by
  unfold aligned at hl hr
  constructor
  · intro hx hx'
    by_cases h : weight p ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hh' : shift q c*p.1 ≤ shift q c*anchor q X := by
        cases q
        · exact Int.mul_le_mul_of_nonneg_left hx' hc
        · simp only [shift,anchor,↓reduceIte,Int.neg_mul]
          have := Int.mul_le_mul_of_nonneg_left hx hc
          omega
      omega
    · omega
  · intro hx hx'
    by_cases h : Y+15 ≤ weight p
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hh' : shift q c*anchor q X ≤ shift q c*p.1 + loss q*c := by
        cases q with
        | false =>
          have := Int.mul_le_mul_of_nonneg_left hx hc
          simp only [shift,anchor,loss,Bool.false_eq_true,↓reduceIte,
            Int.mul_add,Int.mul_comm c 11]
          omega
        | true =>
          have := Int.mul_le_mul_of_nonneg_left hx' hc
          rw [Int.mul_add,Int.mul_comm c 17] at this
          simp only [shift,anchor,loss,↓reduceIte,Int.neg_mul,Int.mul_sub,Int.mul_comm c 6]
          omega
      rw [Int.mul_add,Int.mul_comm b 15] at hh
      rw [Int.mul_sub,Int.mul_one] at hl
      omega
    · omega

theorem east (hb : 0 < b) (hc : 0 ≤ c) (hf : FiniteSupport s.board)
    (he : EscapesEast s) (hn : ¬ EventuallyStandard s)
    (hs : ∀ t, L ≤ b*weight (run s t).pos + shift q c*(run s t).pos.1 ∧
      b*weight (run s t).pos + shift q c*(run s t).pos.1 ≤ L+W) :
    16*b ≤ W + loss q*c + (Int.gcd (2*b) c : Int) := by
  by_cases hw : W + loss q*c + (Int.gcd (2*b) c : Int) < 16*b
  · obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
    obtain ⟨X,Y,hX,hY,hl,hr⟩ := position s q L A hb hc
    have hh (t : Nat) := locked hb hc hl hr hw (hs t)
    exact (hn (detector (X := X) (by omega) (fun p hp => hwhite p (by omega))
      hY (fun i => (hh i).1) (fun i => (hh i).2) he)).elim
  · omega

end LangtonsAnt.Oblique.Gap
