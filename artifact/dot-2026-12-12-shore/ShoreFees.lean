import ShoreLoose
import TideGrid

/-!
# The two-lane face fee

A low odd row has at most two unmatched whites across its two sides.
The table spends at most twice the visit count. Combining both older
ledgers leaves only concentrated or single-spare deficits.
-/
namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal Wall
open Ray (Roster)

/-- Number e of spare labels facing the seam, m of the two matched
    whites facing it, and the transit alignment flag. -/
def fee (e m : Nat) (z : Bool) : Nat :=
  if e=0 then
    if m=0 then if z then 3 else 6
    else if m=2 then if z then 5 else 2
    else 4
  else if e=1 then
    if m=0 then if z then 5 else 7
    else if m=2 then if z then 7 else 4
    else 6
  else
    if m=0 then if z then 7 else 10
    else if m=2 then if z then 9 else 6
    else 8

theorem range_fee (e m : Nat) (z : Bool) : 2 ≤ fee e m z ∧ fee e m z ≤ 10 := by
  unfold fee
  repeat' first | split | decide

theorem cheap {e m : Nat} {z : Bool} (hc : fee e m z < 3) : e=0 ∧ m=2 ∧ z=false := by
  unfold fee at hc
  split at hc
  · split at hc
    · split at hc <;> contradiction
    · split at hc
      · split at hc <;> simp_all
      · contradiction
  · split at hc <;> repeat' first | split at hc | contradiction

theorem row_table :
    ∀ e f m : Fin 3, ∀ z : Bool, e.val+f.val ≤ 2 →
      fee e m z + fee f (2-m.val) z ≤ 2*(4+e.val+f.val) := by decide +kernel

def exception (e m : Nat) (a : Bool) (f n : Nat) (b : Bool) :=
  (e=0 ∧ m=2 ∧ a=false) ∨ (f=0 ∧ n=2 ∧ b=false) ∨
  (e=2 ∧ m=2 ∧ a=false ∧ f+n≤3) ∨ (f=2 ∧ n=2 ∧ b=false ∧ e+m≤3) ∨
  (e=1 ∧ f=1 ∧ ((m=2 ∧ n=1 ∧ a=false) ∨ (m=1 ∧ n=2 ∧ b=false) ∨
    (m=0 ∧ n=0 ∧ a=true ∧ b=true)))

instance (e m : Nat) (a : Bool) (f n : Nat) (b : Bool) :
    Decidable (exception e m a f n b) := by unfold exception;infer_instance

theorem deficit :
    ∀ e f m n : Fin 3, ∀ a b : Bool,
      26 ≤ Ray.fee e m a + Ray.fee f n b →
      16 ≤ Tide.fee e m a + Tide.fee f n b →
      fee e m a + fee f n b < 11 →
      exception e m a f n b := by decide +kernel

variable {P : Nat} {r : Nat → Bool} {t : Int}

def cost (q : Roster P r t) (b : Bool) := fee (q.extra b).length (q.matched b) q.align

theorem paid (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (q : Roster P r t) (hv : visits P r t ≤ 7) :
    cost q false + cost q true ≤ 2*visits P r t := by
  have he := q.extras_two h hd hv
  have hm := q.count
  unfold cost
  rw [q.total_eq,show q.matched true=2-q.matched false by omega]
  exact row_table ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨q.matched false,Nat.lt_succ_of_le (q.limit false)⟩ q.align he

end LangtonsAnt.OddTransit.Shore
