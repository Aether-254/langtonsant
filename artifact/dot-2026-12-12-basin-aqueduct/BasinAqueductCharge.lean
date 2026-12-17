import BasinCisternReport

/-!
# A common charge for every positive run size

For a singleton or a dimer the improved counts are 3 and 6.
From three columns on, this is the earlier Dike price. The
surcharge over three queries per column is positive precisely
from four columns on.
-/
namespace LangtonsAnt.Basin.Aqueduct
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def extra (m : Nat) := (2*m-5)/3

def charge (m : Nat) := 3*m+extra m

theorem correction (u : 0<m) :
    charge m = Dike.peaks m + (if m≤2 then 1 else 0) := by
  unfold charge extra Dike.peaks
  split <;> omega

theorem zero : extra m=0 ↔ m≤3 := by
  unfold extra
  omega

theorem unit (a : 0<k) (p : Profile s q P k r d) (t : Spit.Three s q P k r d)
    (b : Cistern.Dimer s q P k r d) (u : Maximal k (columns s q P k r) c m) :
    charge m≤(Strand.bill s q P k r d c m).length := by
  have pos := u.pos
  by_cases e : m=1
  · subst m
    have h := (isolated u).mp rfl
    exact t.single a (List.mem_filter.mpr ⟨u.first,decide_eq_true h⟩)
  by_cases f : m=2
  · subst m
    exact b c u
  rw [correction pos,ite_eq_right (show ¬m≤2 by omega),Nat.add_zero]
  exact p.plain _ _ u.pos (Nat.le_of_lt u.short) u.slab

theorem payment (a : 0<k) (p : Profile s q P k r d) (t : Spit.Three s q P k r d)
    (b : Cistern.Dimer s q P k r d) (u : c∈starts k (columns s q P k r)) :
    charge (extent k (columns s q P k r) c) ≤ (share s q P k r d c).length :=
  unit a p t b (maximal (residues s q P a r) u)

end LangtonsAnt.Basin.Aqueduct
