import SnowShore

/-!
# The extra contact when all repeat budgets are allowed

The comparison uses just the common domain of the two preceding
closed formulas. All subtractions are truncated natural ones.
The zero coefficient case is included explicitly.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore
open Beacon

variable {q a p : Nat}

theorem same_cost (hp : 5*q≤2*p) (hs : 4*p≤11*q) (_ha : 8*q≤a+2*p) :
    broad q a p=narrow q a p ↔ q=0 ∨ a≤3*q := by
  unfold broad narrow
  omega

theorem same_prices (hp : 5*q≤2*p) (hs : 4*p≤11*q) (ha : 8*q≤a+2*p) :
    (∀ C, Whole q a p C ↔ Pays q a p C) ↔ q=0 ∨ a≤3*q := by
  rw [←same_cost hp hs ha]
  constructor
  · intro h
    apply Nat.le_antisymm
    · exact (global_formula hp hs ha).mp ((h _).mpr
        ((restricted_formula hp hs ha).mpr (Nat.le_refl _)))
    exact (restricted_formula hp hs ha).mp ((h _).mp
      ((global_formula hp hs ha).mpr (Nat.le_refl _)))
  intro he C
  rw [global_formula hp hs ha,restricted_formula hp hs ha,he]

theorem blank : Last 0 1 8 := by
  obtain ⟨hd,hb,_,hv,_⟩ := Rail.even 0
  change Survey.reach (Rail.evenLine 0).toState 8=7 at hv
  refine ⟨⟨Rail.evenLine 0,hd,hb,by omega⟩,?_⟩
  intro n hn
  exact hn.bound

theorem separates (hp : 5*q≤2*p) (hs : 4*p≤11*q) (ha : 8*q≤a+2*p)
    (hq : 0<q) (hg : 3*q<a) :
    Pays q a p (narrow q a p) ∧ Last 0 1 8 ∧
    a*0+p*1+narrow q a p<q*8 ∧ ¬Whole q a p (narrow q a p) := by
  have he : a*0+p*1+narrow q a p<q*8 := by unfold narrow;omega
  exact ⟨(restricted_formula hp hs ha).mpr (Nat.le_refl _),blank,he,
    fun h => Nat.not_le_of_lt he (h 0 1 8 blank)⟩

#print axioms same_cost
#print axioms same_prices
#print axioms blank
#print axioms separates
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore
