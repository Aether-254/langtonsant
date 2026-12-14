import RayRoster

/-!
# A finite price table for the two faces of an odd row

The price uses the number of unmatched whites pointing into a seam,
the number of matched whites pointing there, and the alignment of
the two through lanes. The total price is paid with five units per
visit. The target revenue per seam is 26.
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
open Light (lane right)

def fee (e m : Nat) (a : Bool) : Nat :=
  if e = 0 then
    if m = 0 then if a then 9 else 13
    else if m = 2 then if a then 11 else 7
    else 9
  else if e = 1 then
    if m = 1 then 15 else if m = 2 ∧ a=false then 12 else 14
  else if e = 2 ∧ m = 2 ∧ a=false then 17 else 19

theorem range_fee (e m : Nat) (a : Bool) : 7 ≤ fee e m a ∧ fee e m a ≤ 19 := by
  unfold fee
  repeat' first | split | decide

theorem pay_table :
    ∀ e f : Fin 4, ∀ m : Fin 3, ∀ a : Bool,
      fee e m a + fee f (2-m.val) a ≤ 5*(4+e.val+f.val) := by decide +kernel

theorem pay_row {e f m n : Nat} (a : Bool) (hm : m+n=2) :
    fee e m a + fee f n a ≤ 5*(4+e+f) := by
  by_cases h : 4 ≤ e+f
  · have := range_fee e m a
    have := range_fee f n a
    omega
  rw [show n=2-m by omega]
  exact pay_table ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨m,by omega⟩ a

theorem junction {e f m n : Nat} {a b : Bool}
    (h : 2 ≤ e+f) (he : e+f=2 → m=2 → n=2 → a=false → b=false → False) :
    26 ≤ fee e m a + fee f n b := by
  by_cases hg : 3 ≤ e
  · have := range_fee f n b
    rw [show fee e m a = 19 by simp [fee,show e≠0 by omega,show e≠1 by omega,show e≠2 by omega]]
    omega
  by_cases hj : 3 ≤ f
  · have := range_fee e m a
    rw [show fee f n b = 19 by simp [fee,show f≠0 by omega,show f≠1 by omega,show f≠2 by omega]]
    omega
  unfold fee
  split <;> split <;> grind (splits := 24) (gen := 6)

variable {P : Nat} {r : Nat → Bool} {t : Int}
namespace Roster
variable (q : Roster P r t)

def align := decide (lane P r q.up = right P r (lane P r q.down))

def matched (b : Bool) :=
  (if beta r q.wu=b then 1 else 0) + (if beta r q.wd=b then 1 else 0)

def price (b : Bool) := fee (q.extra b).length (q.matched b) q.align

theorem count : q.matched false + q.matched true = 2 := by
  cases e : beta r q.wu <;> cases f : beta r q.wd <;> simp [matched,e,f]

theorem limit (b : Bool) : q.matched b ≤ 2 := by
  have := q.count
  cases b <;> omega

theorem both (b : Bool) : q.matched b = 2 ↔ beta r q.wu=b ∧ beta r q.wd=b := by
  unfold matched
  split <;> split <;> simp_all

theorem neither (b : Bool) : q.matched b = 0 ↔ beta r q.wu≠b ∧ beta r q.wd≠b := by
  unfold matched
  split <;> split <;> simp_all

theorem paid : q.price false + q.price true ≤ 5*visits P r t := by
  have := q.total
  have := pay_row (e:=(q.extra false).length) (f:=(q.extra true).length) q.align q.count
  unfold price
  omega

end Roster
end LangtonsAnt.OddTransit.Ray
