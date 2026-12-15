import QuiltContain

/-!
# Complete matrix and fooling set with a prescribed initial count
-/
namespace LangtonsAnt.Pigment.Quilt
open Calyx Ledger
set_option maxHeartbeats 1000000
variable {xs ys : List Bool} {n C : Nat}

def May (n C : Nat) (w : List Bool) := w∈Gloss.dictionary (16*n+12) C

theorem priced (a : xs.length=n) (b : ys.length=n) :
    May n C (pair xs ys) ↔ Fits xs ys ∧ 8*n+7≤C := by
  have e := a.trans b.symm
  have l : (pair xs ys).length=16*n+12 := by rw [(size e).1,a]
  constructor
  · intro t
    obtain ⟨u,d⟩ := Gloss.sound t
    have h := (containment e).mp (by
      unfold Real;rw [l];exact Prism.tree_iff.mpr ⟨_,u⟩)
    change Prism.dark (pair xs ys)≤C at d
    rw [(value h).2,a] at d
    exact ⟨h,d⟩
  rintro ⟨h,v⟩
  have r := (containment e).mpr h
  unfold Real at r
  rw [l] at r
  refine Gloss.at_most.mpr ⟨model _,?_,(Gloss.sound r).1⟩
  change Prism.dark (pair xs ys)≤C
  rwa [(value h).2,a]

theorem diagonal (h : 8*n+7≤C) (a : xs.length=n) : May n C (pair xs xs) :=
  (priced a a).mpr ⟨refl xs,h⟩

theorem cross (a : xs.length=n) (b : ys.length=n) (ne : xs≠ys) :
    ¬Real (pair xs ys) ∨ ¬Real (pair ys xs) := by
  by_cases h : Real (pair xs ys)
  · exact .inr fun t => ne (anti (necessary (a.trans b.symm) h)
      (necessary (b.trans a.symm) t))
  exact .inl h

theorem exact_ink (a : xs.length=n) (b : ys.length=n) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧ f.pos=(0,0) ∧
      f.dir=.north ∧ tape f.toState (16*n+12)=pair xs ys) ↔ Fits xs ys ∧ 8*n+7≤C :=
  (Gloss.exact_count.symm).trans (priced a b)

#print axioms priced
#print axioms diagonal
#print axioms cross
#print axioms exact_ink
end LangtonsAnt.Pigment.Quilt
