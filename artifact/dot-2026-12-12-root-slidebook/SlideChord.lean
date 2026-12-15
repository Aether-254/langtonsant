import SlideSweep

/-!
# Explicit chords for sliding support on short widths

Use the four successive width intervals [4,8], [8,20], [20,48],
and [48,56]. These are lower bounds on sums of support sizes.
There is no claim that the sum bounds are sharp.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

variable {r R x y L : Nat}

theorem across (h₀ : ∀ t, r≤rangeSize t x) (h₁ : ∀ t, R≤rangeSize t y)
    (hl : x≤L) (hu : L≤y) (s : State) :
    R*(L-x)+r*(y-L) ≤ load s L (y-x) := by
  have he : (L-x)+(y-L)=y-x := by omega
  have h₁' : ∀ t, R≤rangeSize t (x+((L-x)+(y-L))) := by
    rwa [he,Nat.add_sub_of_le (Nat.le_trans hl hu)]
  have ht := chord (b:=L-x) (a:=y-L) h₀ h₁' s
  rwa [he,Nat.add_sub_of_le hl] at ht

theorem first (hc : Verified) (hl : 4≤L) (hu : L≤8) (s : State) :
    2*L+8 ≤ load s L 4 := by
  have ha : ∀ t, 4≤rangeSize t 4 := cost hc (m:=3) (by decide) (by decide)
  have hb : ∀ t, 6≤rangeSize t 8 := cost hc (m:=5) (by decide) (by decide)
  have ht := across ha hb hl hu s
  change _≤load s L 4 at ht
  omega

theorem second (hc : Verified) (hl : 8≤L) (hu : L≤20) (s : State) :
    4*L+40 ≤ load s L 12 := by
  have ha : ∀ t, 6≤rangeSize t 8 := cost hc (m:=5) (by decide) (by decide)
  have hb : ∀ t, 10≤rangeSize t 20 := cost hc (m:=9) (by decide) (by decide)
  have ht := across ha hb hl hu s
  change _≤load s L 12 at ht
  omega

theorem third (hc : Verified) (hl : 20≤L) (hu : L≤48) (s : State) :
    8*L+120 ≤ load s L 28 := by
  have ha : ∀ t, 10≤rangeSize t 20 := cost hc (m:=9) (by decide) (by decide)
  have hb : ∀ t, 18≤rangeSize t 48 := cost hc (m:=17) (by decide) (by decide)
  have ht := across ha hb hl hu s
  change _≤load s L 28 at ht
  omega

theorem fourth (hc : Verified) (hl : 48≤L) (hu : L≤56) (s : State) :
    L+96 ≤ load s L 8 := by
  have ha : ∀ t, 18≤rangeSize t 48 := cost hc (m:=17) (by decide) (by decide)
  have hb : ∀ t, 19≤rangeSize t 56 := cost hc (m:=18) (by decide) (by decide)
  have ht := across ha hb hl hu s
  change _≤load s L 8 at ht
  omega

theorem load_add (s : State) (L n k : Nat) :
    load s L (n+k) = load s L n+load (run s n) L k := by
  induction k with
  | zero => simp [load_zero]
  | succ k ih =>
    rw [show n+(k+1)=n+k+1 by omega,load_succ,ih,load_succ _ _ k,
      ←run_add,Nat.add_assoc]

theorem repeat_blocks {g H : Nat}
    (h₀ : ∀ t, r≤rangeSize t L) (h₁ : ∀ t, H≤load t L g) (s : State) (n : Nat) :
    H*(n/g) + r*(n%g) ≤ load s L n := by
  have he (k : Nat) : H*k≤load s L (g*k) := by
    induction k with
    | zero => simp [load_zero]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_succ,load_add]
      exact Nat.add_le_add ih (h₁ _)
  have hf := Nat.add_le_add (he (n/g)) (load_floor h₀ (run s (g*(n/g))) (n%g))
  rwa [←load_add,Nat.add_comm (g*(n/g)),Nat.mod_add_div] at hf

end
end LangtonsAnt.RangePower.Root.TraceBook.Slide
