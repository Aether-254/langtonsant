import CurrentPair
import TideRevenue
import TideGrid

/-!
# Two units per visit on three lanes

The fees at the two faces add exactly to twice the row mass. When
the two opposite faces fail to raise eleven units, their possible
states are tightly constrained by the current and the earlier fees.
-/
namespace LangtonsAnt.OddTransit.Gulf
open TwoCellDiagonal Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def base (s : Bool) (m : Nat) (z : Bool) : Nat :=
  if s then
    if m=0 then if z then 3 else 5
    else if m=2 then if z then 4 else 2
    else 3
  else
    if m=0 then if z then 4 else 6
    else if m=2 then if z then 5 else 3
    else 5

def fee (s : Bool) (e m : Nat) (z : Bool) := base s m z + 2*e

def cost (q : Roster P r t) (s : Bool) := fee s (q.extra s).length (q.matched s) q.align

theorem pay_table : ∀ m : Fin 3, ∀ z : Bool,
    base false m z + base true (2-m.val) z = 8 := by decide +kernel

theorem paid (q : Roster P r t) :
    cost q false + cost q true = 2*visits P r t := by
  have hm := q.count
  have := pay_table ⟨q.matched false,Nat.lt_succ_of_le (q.limit false)⟩ q.align
  simp only [show 2-q.matched false=q.matched true by omega] at this
  unfold cost fee
  rw [q.total_eq]
  omega

theorem range (s : Bool) (e m : Nat) (z : Bool) :
    (if s then 2 else 3) + 2*e ≤ fee s e m z := by
  unfold fee base
  repeat' first | split | omega

theorem cheap (q : Roster P r t) (hc : cost q false < 4) :
    (q.extra false).length=0 ∧ q.matched false=2 ∧ q.align=false := by
  simp only [cost,fee,base,Bool.false_eq_true,↓reduceIte] at hc
  split at hc <;> repeat' first | split at hc | omega | contradiction
  all_goals grind

def gate (e f m n : Nat) (z w : Bool) : Prop :=
  z=true ∨ w=true → ((e+m)%3=(f+n)%3 ↔ z=w)

instance (e f m n : Nat) (z w : Bool) : Decidable (gate e f m n z w) := by
  unfold gate
  infer_instance

theorem open_gate (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (L : Roster P r t) (H : Roster P r (t+2)) :
    gate (L.extra true).length (H.extra false).length (L.matched true) (H.matched false)
      L.align H.align := by
  have h₁ := Current.lane_law h (by rw [hd];rfl) L H
  simp only [Current.difference,Current.x,hd] at h₁
  have al : L.align=true ↔ (3:Int) ∣
      (wordPos r L.down).1+1-(wordPos r L.up).1 := by
    rw [Roster.align,decide_eq_true_eq,←Spark.offset_iff,hd]
  have ah : H.align=true ↔ (3:Int) ∣
      (wordPos r H.down).1+1-(wordPos r H.up).1 := by
    rw [Roster.align,decide_eq_true_eq,←Spark.offset_iff,hd]
  unfold gate
  cases e : L.align <;> cases f : H.align <;> simp [e,f] at al ah ⊢ <;> omega

set_option synthInstance.maxSize 1024 in
theorem deficit : ∀ e f m n : Fin 3, ∀ z w : Bool,
    26 ≤ Ray.fee e m z + Ray.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    gate e f m n z w →
    fee true e m z + fee false f n w < 11 →
    (e.val=0 ∧ m.val=2 ∧ z=false) ∨
    (f.val=0 ∧ n.val=2 ∧ w=false) ∨
    (e.val=1 ∧ f.val=0 ∧ m.val=1 ∧ n.val=2 ∧ w=true) ∨
    (e.val+f.val=2 ∧ m.val=1 ∧ n.val=2 ∧
      ((e.val=0 ∧ z=false) ∨ e.val=1)) := by decide +kernel

end LangtonsAnt.OddTransit.Gulf
