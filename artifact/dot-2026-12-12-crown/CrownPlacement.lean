import CrownDetector
import RecordPrice
import GapPlacement

namespace LangtonsAnt.Oblique.Crown
open WidthTen Tilt DiagonalStrip
open Record (surcharge)
variable {s : State} {X Y L W b c : Int} {k : Nat} {D : Row → Prop}

theorem locked (ha : c<b) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : L-surcharge b c-(Int.gcd (2*b) c : Int) ≤ Gap.aligned true b c X Y)
    (hr : Gap.aligned true b c X Y < L-surcharge b c)
    (hw : W+21*c+(Int.gcd (2*b) c : Int)+surcharge b c < 16*b)
    {p : Point} (hp : L ≤ b*weight p-c*p.1 ∧ b*weight p-c*p.1 ≤ L+W) :
    (X-6 ≤ p.1 → Y ≤ weight p) ∧
    (X+6 ≤ p.1 → Y+2 ≤ weight p) ∧
    (p.1 ≤ X+15 → weight p ≤ Y+14) ∧
    (p.1 ≤ X+16 → weight p ≤ Y+15) := by
  simp only [Gap.aligned,Gap.anchor,Gap.shift,↓reduceIte,Int.neg_mul,
    Int.mul_sub,Int.mul_one,Int.mul_comm c 6] at hl hr
  have h0 := Int.le_max_left 0 (2*b-12*c)
  have h1 := Int.le_max_right 0 (2*b-12*c)
  unfold surcharge at hl hr hw
  refine ⟨fun hx => ?_,fun hx => ?_,fun hx => ?_,fun hx => ?_⟩
  · by_cases h : weight p ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_sub,Int.mul_comm c 6] at hg
      rw [Int.mul_sub,Int.mul_one] at hh
      omega
    · omega
  · by_cases h : weight p ≤ Y+1
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_add,Int.mul_comm c 6] at hg
      rw [Int.mul_add,Int.mul_one] at hh
      omega
    · omega
  · by_cases h : Y+15 ≤ weight p
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_add,Int.mul_comm c 15] at hg
      rw [Int.mul_add,Int.mul_comm b 15] at hh
      omega
    · omega
  · by_cases h : Y+16 ≤ weight p
    · have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      have hg := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_add,Int.mul_comm c 16] at hg
      rw [Int.mul_add,Int.mul_comm b 16] at hh
      omega
    · omega

theorem east (hro : Roster D) (htm : TimedRight D k) (hs : Record.Safe k D)
    (ha : c < b) (hb : 0 < b) (hc : 0 ≤ c) (hf : FiniteSupport s.board)
    (he : EscapesEast s) (hn : ¬ EventuallyStandard s)
    (ht : ∀ t, L ≤ b*weight (run s t).pos-c*(run s t).pos.1 ∧
      b*weight (run s t).pos-c*(run s t).pos.1 ≤ L+W) :
    16*b ≤ W+21*c+(Int.gcd (2*b) c : Int)+surcharge b c := by
  by_cases hw : W+21*c+(Int.gcd (2*b) c : Int)+surcharge b c < 16*b
  · obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
    obtain ⟨X,Y,hX,hY,hl,hr⟩ := Gap.position s true (L-surcharge b c) A hb hc
    obtain ⟨N,hN⟩ := he (X+17)
    have hh (t : Nat) := locked ha hb hc hl hr hw (ht t)
    obtain ⟨T,hT⟩ := detector (X:=X) (N:=N) hro htm hs (by omega)
      (fun p hp => hwhite p (by omega)) hY (fun i _ hx _ => (hh i).1 hx)
      (fun i _ hx _ => (hh i).2.1 hx) (fun i _ hx => (hh i).2.2.1 hx)
      (fun i hx => (hh i).2.2.2 (by omega))
      (Int.le_of_lt (hN N (Nat.le_refl _)))
    exact (hn ⟨T,_,⟨.inl rfl,.inr rfl⟩,hT⟩).elim
  · omega

end LangtonsAnt.Oblique.Crown
