import WedgeDetector
import GapPlacement

namespace LangtonsAnt.Oblique.Wedge
open Tilt DiagonalStrip

variable {s : State} {X Y L W b c : Int} {good : Nat → Bool}

theorem locked (hb : 0 < b) (hc : 0 ≤ c)
    (hl : L - (Int.gcd (2*b) c : Int) ≤ Gap.aligned false b c X Y)
    (hr : Gap.aligned false b c X Y < L)
    (hw : W + 10*c + (Int.gcd (2*b) c : Int) < 16*b)
    {p : Point}
    (hp : L ≤ b*weight p+c*p.1 ∧ b*weight p+c*p.1 ≤ L+W) :
    (p.1 ≤ X+1+10 → Y ≤ weight p) ∧
    (X+1 ≤ p.1 → weight p ≤ Y+14) := by
  simp only [Gap.aligned,Gap.anchor,Gap.shift,Bool.false_eq_true,↓reduceIte,
    Int.mul_sub,Int.mul_one,Int.mul_add,Int.mul_comm c 11] at hl hr
  constructor
  · intro hx
    by_cases h : weight p ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      simp only [Int.mul_add,Int.mul_one,Int.mul_comm c 10] at hg
      rw [Int.mul_sub,Int.mul_one] at hh
      omega
    · omega
  · intro hx
    by_cases h : Y+15 ≤ weight p
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_add,Int.mul_one] at hg
      rw [Int.mul_add,Int.mul_comm b 15] at hh
      omega
    · omega

theorem east (htab : Corner.Safe good) (hb : 0 < b) (hc : 0 ≤ c)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hn : ¬ EventuallyStandard s)
    (hs : ∀ t, L ≤ b*weight (run s t).pos+c*(run s t).pos.1 ∧
      b*weight (run s t).pos+c*(run s t).pos.1 ≤ L+W) :
    16*b ≤ W + 10*c + (Int.gcd (2*b) c : Int) := by
  by_cases hw : W + 10*c + (Int.gcd (2*b) c : Int) < 16*b
  · obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
    obtain ⟨X,Y,hX,hY,hl,hr⟩ := Gap.position s false L A hb hc
    have hh (t : Nat) := locked hb hc hl hr hw (hs t)
    exact (hn (detector (X := X+1) htab (by omega) (fun p hp => hwhite p (by omega))
      hY (fun i _ => (hh i).1) (fun i hx _ => (hh i).2 hx) he)).elim
  · omega

end LangtonsAnt.Oblique.Wedge
