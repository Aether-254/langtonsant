import FoldProspect

/-!
# Chaining finite patches

Both the board transfer and the ledger transfer compose.
No claim is made about the future of an isolated patch.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {F n m t q : Nat} {l u r : List Int} {d e : Int}

theorem Patch.extend (h : Patch F n l u d t)
    (hi : ∀ j, j<q → 0≤(run (seed F u) j).pos.1) (Y : Int) (hy : 0≤Y) :
    prior F l (Y+n) ++ visits (seed F l) (Y+n) (t+q) =
      (prior F u Y ++ visits (seed F u) Y q).map (·+d) := by
  have hv : visits (run (seed F l) t) (Y+n) q=
      (visits (seed F u) Y q).map (·+d) := by
    apply visits_shift _ _ (n,d)
    intro j hj
    have hh := mirror_prefix (n:=j) h.copy (fun i hi' => hi i (by omega))
    exact ⟨hh.1,hh.2.1⟩
  rw [visits_add,←List.append_assoc,h.ledger Y hy,hv,List.map_append]

theorem Patch.compose (h : Patch F n l u d t) (g : Patch F m u r e q) :
    Patch F (n+m) l r (d+e) (t+q) := by
  refine ⟨h.fuel,by have := h.duration;omega,?_,?_,?_⟩
  · intro j hj
    by_cases hj' : j<t
    · exact h.inside j hj'
    have hx := congrArg Prod.fst (mirror_prefix (n:=j-t) h.copy
      (fun i hi => g.inside i (by omega))).1
    simp only [addPoint] at hx
    rw [←run_add,show t+(j-t)=j by omega] at hx
    have := g.inside (j-t) (by omega)
    omega
  · rw [run_add]
    have hw : (((n+m:Nat):Int),d+e)=addPoint (m,e) (n,d) := by
      apply Prod.ext <;> simp only [addPoint,Int.natCast_add] <;> omega
    rw [hw]
    exact mirrors_join (mirror_prefix h.copy g.inside) g.copy (Int.natCast_nonneg m)
  · intro Y hy
    rw [show Y+((n+m:Nat):Int)=Y+m+n by omega,h.extend g.inside _ (by omega),
      g.ledger Y hy,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_def]
    omega

theorem Patch.tile (h : Patch F n l l d q) : EasternTile (seed F l) 0 q (n,d) :=
  ⟨h.inside,h.copy⟩

theorem Patch.highway (h : Patch F n l l d q) : HighwayFrom (seed F l) 0 q (n,d) := by
  intro i _
  have hm := (h.tile.lift h.duration (Int.natCast_nonneg n) i).2
  exact ⟨hm.1,hm.2.1⟩

#print axioms Patch.extend
#print axioms Patch.compose
#print axioms Patch.highway

end LangtonsAnt.FreshPieces.Fold
