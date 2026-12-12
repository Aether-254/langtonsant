import StripFivePrices

/-!
# Pricing a complete row projection

Both lists may stop mid-excursion. The last unpaired crossing is free.
-/

namespace LangtonsAnt.StripFive

inductive Place where
  | below
  | above
  | here (up : Bool) (x : Slot)

inductive Pass (p : Bool) : Row → Place → List Slot → List Slot → Prop where
  | stop (r q) : Pass p r q [] []
  | enterUp {r x l u} :
      x ∈ ports p → Pass p r (.here true x) l u → Pass p r .below (x::l) u
  | enterDown {r x l u} :
      x ∈ ports p → Pass p r (.here false x) l u → Pass p r .above l (x::u)
  | exitUp {r : Row} {d x l u} {z : Hop} :
      r.hop d x = some z → z.up=true → z.col ∈ ports (!p) →
      Pass p z.row .above l u → Pass p r (.here d x) l (z.col::u)
  | exitDown {r : Row} {d x l u} {z : Hop} :
      r.hop d x = some z → z.up=false →
      Pass p z.row .below l u → Pass p r (.here d x) (z.col::l) u

private def Safe (p : Bool) (r : Row) (q : Place) (l u : List Slot) : Prop :=
  match q with
  | .below => charge l ≤ charge u + (price p r).base
  | .above => ∀ a ∈ ports p, ∀ b ∈ ports (!p),
      charge (a::l) ≤ charge (b::u) + (price p r).over a b
  | .here d x => ∀ a ∈ ports p, charge (a::l) ≤ charge u + r.pay p d x a

variable {p : Bool} {r : Row} {q : Place} {l u : List Slot}

private theorem Pass.safe (hp : Pass p r q l u) : Safe p r q l u := by
  induction hp with
  | stop r q =>
    cases q <;> simp [Safe,charge]
  | @enterUp r x l u hx _ ih =>
    have hb := ((row_bound p r).2 x hx).1
    exact Nat.le_trans (ih x hx) (Nat.add_le_add_left hb _)
  | @enterDown r x l u hx _ ih =>
    intro a ha b hb
    have hc := ((row_bound p r).2 x hx).2 a ha b hb
    have hh := ih a ha
    rw [charge]
    omega
  | exitUp he hd hx _ ih =>
    intro a ha
    rw [Row.pay,he]
    simp only [hd,↓reduceIte]
    exact ih a ha _ hx
  | exitDown he hd _ ih =>
    intro a _
    rw [charge,Row.pay,he]
    simp only [hd,Bool.false_eq_true,↓reduceIte]
    simp only [Safe] at ih
    omega

theorem Pass.balance (hp : Pass p r .below l u) :
    charge l ≤ charge u + (price p r).base :=
  hp.safe

theorem Pass.six (hp : Pass p r .below l u) : charge l ≤ charge u + 6 :=
  Nat.le_trans hp.balance (Nat.add_le_add_left (row_bound p r).1 _)

theorem charge_length (l : List Slot) : l.length ≤ 2 * charge l + 1 := by
  induction l using charge.induct with
  | case1 a b l ih =>
    have hf : 1 ≤ fee a b := by cases a <;> cases b <;> decide
    rw [List.length_cons,List.length_cons,charge]
    omega
  | case2 l h =>
    cases l with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l => exact False.elim (h a b l rfl)

end LangtonsAnt.StripFive
