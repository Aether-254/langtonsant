import BasinAqueductLedger

/-!
# Density consequences of the size-sensitive charge

At most three free columns per run; two units per unit of paid excess.
If the wall is completely occupied there are no cyclic starts, and the
independent full-circle bound takes the place of the interval sum.
-/
namespace LangtonsAnt.Basin.Aqueduct
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem amortized (u : List Nat) :
    u.sum ≤ 3*u.length + 2*(u.map extra).sum := by
  induction u with
  | nil => simp
  | cons m u ih =>
    have h : m≤3+2*extra m := by unfold extra;omega
    simp only [List.sum_cons,List.length_cons,List.map_cons]
    omega

theorem excess (h : Residues k l) (nd : l.Nodup) (g : ¬Full k l) :
    l.length≤3*(starts k l).length+2*premium k l := by
  have u := amortized (widths k l)
  rw [total h nd g,show (widths k l).length=(starts k l).length from List.length_map _] at u
  exact u

structure Tariff (k : Nat) (l : List Int) (A Z : Nat) : Prop where
  size : 3*A+premium k l≤Z
  basic : 3*A≤Z
  starts : 7*A≤2*Z+3*(Estuary.starts k l).length
  space : 10*A≤2*Z+3*k
  full : Full k l → 11*A≤3*Z
  sparse : Z=3*A → A≤3*(Estuary.starts k l).length ∧ 4*A≤3*k

theorem tariff {lo : Int} (a : 0<k) (p : Profile s q P k r d) (t : Spit.Three s q P k r d)
    (b : Cistern.Dimer s q P k r d) (w : Wall s q P k r lo) :
    Tariff k (columns s q P k r) (phases s q P r 0).length
      (Lagoon.matching s q P k r d).length := by
  unfold Wall at w
  have f := w.space
  by_cases g : Full k (columns s q P k r)
  · have e := (w.saturated a).mp g
    have u := Shoal.solid a p g
    have v := List.eq_nil_of_length_eq_zero (w.zero.mpr (.inr g))
    have z : premium k (columns s q P k r)=0 := by rw [premium,widths,v];rfl
    exact ⟨by omega,by omega,by omega,by omega,fun _ => by omega,fun _ => by omega⟩
  have m := excess w.valid w.unique g
  have u := (proper a p t b w.unique g).1
  rw [w.card] at m u
  exact ⟨u,by omega,by omega,by omega,fun e => False.elim (g e),fun _ => by omega⟩

end LangtonsAnt.Basin.Aqueduct
