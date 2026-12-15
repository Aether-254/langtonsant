import AtollGate

/-!
# A three-unit price per visit

The two tables are directional. A low row has at most three spares
in total. The special crowded tariff is reserved for the nonaligned
zero-spare face with both matched whites present.
-/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def up (e m : Nat) (z : Bool) : Nat :=
  if e=0 then
    if m=0 then if z then 5 else 9
    else if m=1 then if z then 5 else 6
    else if z then 7 else 4
  else if e=1 then
    if m=0 then if z then 9 else 11
    else if m=1 then if z then 8 else 9
    else if z then 9 else 7
  else if e=2 then
    if m=0 then if z then 12 else 11
    else if m=1 then if z then 11 else 12
    else if z then 12 else 10
  else 12

def down (e m : Nat) (z : Bool) : Nat :=
  if e=0 then
    if m=0 then if z then 5 else 8
    else if m=1 then if z then 7 else 6
    else if z then 5 else 3
  else if e=1 then
    if m=0 then if z then 8 else 10
    else if m=1 then if z then 10 else 8
    else if z then 8 else 6
  else if e=2 then
    if m=0 then if z then 11 else 12
    else if m=1 then 12
    else if z then 12 else 9
  else 12

def fee (s : Bool) (e m : Nat) (z : Bool) := if s then up e m z else down e m z

def cost (q : Roster P r t) (s : Bool) :=
  fee s (q.extra s).length (q.matched s) q.align

def crowded (e m : Nat) (z : Bool) : Prop := e=0 ∧ m=2 ∧ z=false

instance (e m : Nat) (z : Bool) : Decidable (crowded e m z) := by
  unfold crowded
  infer_instance

theorem pay_table : ∀ e f : Fin 4, ∀ m : Fin 3, ∀ z : Bool,
    e.val+f.val ≤ 3 →
    fee true e m z + fee false f (2-m.val) z ≤ 3*(4+e.val+f.val) := by decide +kernel

theorem limit : ∀ e : Fin 4, ∀ m : Fin 3, ∀ z s : Bool,
    (if s then 4 else 3) ≤ fee s e m z ∧ fee s e m z ≤ 12 ∧
      (fee s e m z < 5 → crowded e m z) ∧
      11+fee s e m z ≤ 3*(6+e.val+(if m.val=0 ∧ z=false then 1 else 0)) := by decide +kernel

theorem paid (q : Roster P r t) (hv : visits P r t≤7) :
    cost q false + cost q true ≤ 3*visits P r t := by
  have hm := q.count
  have hc := q.total_eq
  have hu := q.limit true
  have hp := pay_table ⟨(q.extra true).length,by omega⟩ ⟨(q.extra false).length,by omega⟩
    ⟨q.matched true,by omega⟩ q.align (by simp only;omega)
  simp only [show 2-q.matched true=q.matched false by omega] at hp
  unfold cost
  omega

theorem bounds (q : Roster P r t) (hv : visits P r t≤7) (s : Bool) :
    (if s then 4 else 3) ≤ cost q s ∧ cost q s ≤ 12 ∧
      (cost q s < 5 → crowded (q.extra s).length (q.matched s) q.align) ∧
      11+cost q s ≤ 3*(6+(q.extra s).length+(if q.matched s=0 ∧ q.align=false then 1 else 0)) := by
  have hc := q.total_eq
  exact limit ⟨(q.extra s).length,by cases s <;> omega⟩
    ⟨q.matched s,Nat.lt_succ_of_le (q.limit s)⟩ q.align s

end LangtonsAnt.OddTransit.Atoll
