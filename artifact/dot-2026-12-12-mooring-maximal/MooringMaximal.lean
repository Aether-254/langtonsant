import MooringTrade

/-!
# The unique strongest clear-gap invoice

All valid splits between the same endpoints have at least as many
stretches as the active-column split, and each redundant cut costs
between one and eighty fee units.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {ds : List Nat}

theorem Chain.trade (q : Chain s N U ds) :
    Trade ds (plan (occupied s N) U ds.sum) := by
  induction ds generalizing U with
  | nil => exact Trade.ident []
  | cons k ds ih =>
    rw [Chain] at q
    have t := ih q.2.2
    rw [List.sum_cons, leading q.2.1 q.1]
    dsimp only
    split
    · exact t.cons k
    exact (t.cons k).compose (Trade.fold q.1 (scanned _ _ _ _).positive)

theorem Chain.optimal (q : Chain s N s.pos.1 ds) {r : Nat} (v : ds.sum=r) :
    (ds.map fee).sum ≤ invoice s N r ∧
      ((ds.map fee).sum=invoice s N r ↔ ds=gaps s N r) := by
  subst r
  exact q.trade.best

theorem Chain.loss (q : Chain s N s.pos.1 ds) {r : Nat} (v : ds.sum=r) :
    (gaps s N r).length ≤ ds.length ∧
    ds.length-(gaps s N r).length ≤ invoice s N r-(ds.map fee).sum ∧
    invoice s N r-(ds.map fee).sum ≤ 80*(ds.length-(gaps s N r).length) := by
  subst r
  have p : Trade ds (gaps s N ds.sum) := q.trade
  have x := p.rebate
  have y := p.ceiling
  have z := p.fewer
  unfold invoice
  omega

theorem unique_best (s : State) (N r : Nat) :
    Chain s N s.pos.1 (gaps s N r) ∧ (gaps s N r).sum=r ∧
      ∀ ds, Chain s N s.pos.1 ds → ds.sum=r →
        (ds.map fee).sum ≤ invoice s N r ∧
          ((ds.map fee).sum=invoice s N r ↔ ds=gaps s N r) :=
  ⟨scanned _ _ _ _,extent _ _ _,fun _ q v => q.optimal v⟩

#print axioms Chain.trade
#print axioms Chain.optimal
#print axioms Chain.loss
#print axioms unique_best
end LangtonsAnt.Foreland.Mooring
