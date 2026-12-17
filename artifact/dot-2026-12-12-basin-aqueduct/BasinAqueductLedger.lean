import BasinAqueductCharge

/-!
# Exact-size ledger on separated lists

The inputs are pointwise prices. A flat concatenation has length equal to
three times total width precisely when every individual width is at most
three and its own payment is exact. Disjointness when applying this identity
to actual phases comes separately from Shoal.complete.
-/
namespace LangtonsAnt.Basin.Aqueduct
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {w : Int → Nat} {b : Int → List Nat}

theorem ledger (h : ∀ c, c∈l → charge (w c)≤(b c).length) :
    3*(l.map w).sum+((l.map w).map extra).sum≤(l.flatMap b).length ∧
    ((l.flatMap b).length=3*(l.map w).sum ↔
      ∀ c, c∈l → w c≤3 ∧ (b c).length=3*w c) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have z := h c (List.mem_cons_self)
    unfold charge at z
    obtain ⟨a,e⟩ := ih (fun i p => h i (List.mem_cons_of_mem c p))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    refine ⟨by omega,?_,?_⟩
    · intro g i p
      rcases List.mem_cons.mp p with rfl|j
      · exact ⟨zero.mp (by omega),by omega⟩
      exact e.mp (by omega) i j
    intro u
    have t := (u c List.mem_cons_self).2
    have v := e.mpr (fun i p => u i (List.mem_cons_of_mem c p))
    omega

def premium (k : Nat) (l : List Int) := ((widths k l).map extra).sum

def Exact (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  ∀ c, c∈starts k (columns s q P k r) →
    extent k (columns s q P k r) c≤3 ∧
    (share s q P k r d c).length=3*extent k (columns s q P k r) c

theorem proper (a : 0<k) (p : Profile s q P k r d) (t : Spit.Three s q P k r d)
    (b : Cistern.Dimer s q P k r d)
    (u : (columns s q P k r).Nodup) (g : ¬Full k (columns s q P k r)) :
    3*(columns s q P k r).length+premium k (columns s q P k r) ≤
        (Lagoon.matching s q P k r d).length ∧
    ((Lagoon.matching s q P k r d).length=3*(columns s q P k r).length ↔
        Exact s q P k r d) := by
  rw [←(complete a u g d).length_eq,←total (residues s q P a r) u g]
  exact ledger (w:=extent k (columns s q P k r)) (b:=share s q P k r d)
    (fun _ hc => payment a p t b hc)

end LangtonsAnt.Basin.Aqueduct
