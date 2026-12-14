import HarborParity
import HarborDirected
import ShoreRevenue

/-!
# A directed three-per-visit tariff

Each face receives a base amount according to its matched whites
and alignment, and three units for each spare white. The upward
and downward tables need not coincide. Only the directed pattern
(1,1,1) → (0,2,1) remains after parity and the previous seam bounds.
-/
namespace LangtonsAnt.OddTransit.Harbor
open TwoCellDiagonal Wall RankPorts.Peek
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def base (s : Bool) (m : Nat) (z : Bool) : Nat :=
  if s then
    if m=0 then if z then 5 else 8
    else if m=2 then if z then 6 else 3
    else if z then 4 else 5
  else
    if m=0 then if z then 6 else 9
    else if m=2 then if z then 6 else 4
    else if z then 8 else 6

def fee (s : Bool) (e m : Nat) (z : Bool) := base s m z + 3*e

def cost (q : Roster P r t) (s : Bool) := fee s (q.extra s).length (q.matched s) q.align

theorem pay_table : ∀ m : Fin 3, ∀ z : Bool,
    base false m z + base true (2-m.val) z ≤ 12 := by decide +kernel

theorem paid (q : Roster P r t) :
    cost q false + cost q true ≤ 3*visits P r t := by
  have hm := q.count
  have := pay_table ⟨q.matched false,Nat.lt_succ_of_le (q.limit false)⟩ q.align
  simp only [show 2-q.matched false=q.matched true by omega] at this
  unfold cost fee
  rw [q.total_eq]
  omega

theorem range (s : Bool) (e m : Nat) (z : Bool) :
    (if s then 3 else 4) ≤ fee s e m z := by
  unfold fee base
  repeat' first | split | omega

theorem cheap (q : Roster P r t) (s : Bool)
    (hc : cost q s < if s then 4 else 6) :
    (q.extra s).length=0 ∧ q.matched s=2 ∧ q.align=false := by
  simp only [cost,fee,base] at hc
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at hc ⊢ <;>
    split at hc <;> repeat' first | split at hc | omega | contradiction
  all_goals grind

theorem deficit : ∀ e f m n : Fin 3, ∀ z w : Bool,
    11 ≤ Shore.fee e m z + Shore.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    (e.val+m.val+bit z)%2=(f.val+n.val+bit w)%2 →
    fee true e m z + fee false f n w < 17 →
    e.val=1 ∧ f.val=0 ∧ m.val=1 ∧ n.val=2 ∧ w=true := by decide +kernel

theorem revenue (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (L : Roster P r t) (H : Roster P r (t+2))
    (hl : visits P r t ≤ 7) (hh : visits P r (t+2) ≤ 7) :
    17 ≤ cost L true + cost H false := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  have he := L.extras_two h hd hl
  have hf := H.extras_two h hd hh
  have hs := Shore.revenue h hd L H hl hh
  have ht := Tide.revenue Tide.checked h hz hk L H
  apply Classical.byContradiction
  intro hc
  obtain ⟨e,f,m,n,w⟩ := deficit ⟨(L.extra true).length,by omega⟩ ⟨(H.extra false).length,by omega⟩
    ⟨L.matched true,Nat.lt_succ_of_le (L.limit true)⟩
    ⟨H.matched false,Nat.lt_succ_of_le (H.limit false)⟩
    L.align H.align hs ht (parity_seam h hd L H) (Nat.lt_of_not_ge hc)
  exact one_spare h hd L H e f m n w

end LangtonsAnt.OddTransit.Harbor
