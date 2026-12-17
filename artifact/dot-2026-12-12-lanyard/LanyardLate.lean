import LanyardParse
import LanyardSolo
import MastWindow

/-!
# Two-mark obstruction excludes pair leaders cofinally

This implication uses the contrapositive of a genuine
first-record trigger. A failed trigger at a single record is
not enough.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Series.solitary (z : Series f r τ x) (h : ¬Quay.Direct f 2) : Solitary τ := by
  obtain ⟨K,b⟩ := Mast.obstruction h
  refine ⟨((K:Int)-Bight.level r (x 0)+1).toNat,?_⟩
  intro i l
  have v := b r (τ i) (τ (i+1)) (x i) (x (i+1)) (by rw [z.level];omega) (z i)
  constructor <;> intro e <;> have w := v (by omega) <;> omega

theorem Series.equivalence (z : Series f r τ x) (a : Prices f) (h : ¬Quay.Direct f 2) :
    Often τ ↔ Constant τ := by
  exact ⟨fun b => ((a.tariff z).tight b).constant (z.solitary h),Constant.often⟩

#print axioms Series.solitary
#print axioms Series.equivalence
end LangtonsAnt.Pigment.Lanyard
