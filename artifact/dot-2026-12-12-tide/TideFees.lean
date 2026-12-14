import RayRevenue

/-!
# Three units per odd visit

After the 26/5 estimate, the only two-face deficits for this smaller
price table have exactly two spare phases and either zero or two
matched predecessors on each side.
-/
namespace LangtonsAnt.OddTransit.Tide
open Ray (Roster)
open TwoCellDiagonal Wall

/-- e unused whites, m matched whites, z alignment of the two lanes. -/
def fee (e m : Nat) (z : Bool) : Nat :=
  if e=0 then
    if m=0 then if z then 4 else 8
    else if m=2 then if z then 7 else 4
    else 6
  else if e=1 then
    if m=0 ∧ z then 8 else if m=2 ∧ z=false then 7 else 9
  else if e=2 then
    if m=0 ∨ (m=2 ∧ z=false) then 10 else 12
  else 12

theorem range_fee (e m : Nat) (z : Bool) : 4 ≤ fee e m z ∧ fee e m z ≤ 12 := by
  unfold fee
  repeat' first | split | decide

theorem pay_table :
    ∀ e f : Fin 4, ∀ m : Fin 3, ∀ z : Bool,
      fee e m z + fee f (2-m.val) z ≤ 3*(4+e.val+f.val) := by decide +kernel

theorem pay_row {e f m n : Nat} (z : Bool) (hm : m+n=2) :
    fee e m z + fee f n z ≤ 3*(4+e+f) := by
  by_cases h : 4 ≤ e+f
  · have := range_fee e m z
    have := range_fee f n z
    omega
  rw [show n=2-m by omega]
  exact pay_table ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨m,by omega⟩ z

theorem deficit_table :
    ∀ e f m n : Fin 3, ∀ a b : Bool,
      26 ≤ Ray.fee e m a + Ray.fee f n b →
      fee e m a + fee f n b < 16 →
      e.val+f.val=2 ∧ (m.val=0 ∨ m.val=2) ∧ (n.val=0 ∨ n.val=2) := by
  decide +kernel

theorem deficit {e f m n : Nat} {a b : Bool} (hm : m≤2) (hn : n≤2)
    (hp : 26 ≤ Ray.fee e m a + Ray.fee f n b)
    (hl : fee e m a + fee f n b < 16) :
    e+f=2 ∧ (m=0 ∨ m=2) ∧ (n=0 ∨ n=2) := by
  have bound (u v : Nat) (z : Bool) (hh : 3 ≤ u) : fee u v z = 12 := by
    simp [fee,show u≠0 by omega,show u≠1 by omega,show u≠2 by omega]
  by_cases he : 3 ≤ e
  · have := range_fee f n b;rw [bound _ _ _ he] at hl;omega
  by_cases hf : 3 ≤ f
  · have := range_fee e m a;rw [bound _ _ _ hf] at hl;omega
  exact deficit_table ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨m,by omega⟩ ⟨n,by omega⟩ a b hp hl

variable {P : Nat} {r : Nat → Bool} {t : Int}

def cost (q : Roster P r t) (b : Bool) : Nat :=
  fee (q.extra b).length (q.matched b) q.align

theorem paid (q : Roster P r t) : cost q false + cost q true ≤ 3 * visits P r t :=
  Nat.le_trans (pay_row _ q.count) (Nat.mul_le_mul_left _ q.total)

end LangtonsAnt.OddTransit.Tide
