import BasinMillReport

/-!
# Every proper cyclic run pays Mill's local charge

Project distinct times in the actual slab to distinct phases
using m+1≤k, then sum over disjoint residue allocations. A
solid wall has no starts; its true price is handled separately.
-/
namespace LangtonsAnt.Basin.Tide
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

def invoice (k : Nat) (l : List Int) := ((widths k l).map Mill.rate).sum

theorem pay (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : c∈starts k (columns s q P k r)) :
    Mill.rate (extent k (columns s q P k r) c) ≤ (Catchment.pool s q P k r c).length := by
  have v := maximal (residues s q P h.speed r) u
  obtain ⟨x,e,a,_⟩ := Tailrace.lift h hc t v
  exact Catchment.projection h e v.short (Mill.price a v.pos)

theorem payments (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    ((v.map (extent k (columns s q P k r))).map Mill.rate).sum ≤
      (v.flatMap (Catchment.pool s q P k r)).length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have a := pay h hc t (u (List.mem_cons_self (a:=c)))
    have b := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add a b

theorem lower (h : March s q P k) (hc : Clear s X) (e : ∀ i, i<P → r≤rank s q i) :
    invoice k (columns s q P k r) ≤ (phases s q P r 3).length := by
  have t := h.floor e
  exact Nat.le_trans (payments h hc t _ (fun _ z => z))
    (Catchment.pooled (residues s q P h.speed r) (Estuary.distinct h t))

theorem turn (h : Residues k l) (r : Int) :
    widths k (l.map (relabel k r)) = widths k l := by
  unfold widths
  rw [turn_starts h,List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_def,extent]
  apply congrArg (fun t : List Nat => t.headD k)
  unfold spaces
  apply List.filter_congr
  intro i _
  have e : (relabel k r c+i)%(k:Int) = relabel k r (c+i) := by
    unfold relabel
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show c-r+i=c+i-r by omega]
  simp only [e,Estuary.normalized h]

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) :
    invoice k (columns s q P k r) ≤ (phases s q P (r-3) 3).length := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  unfold invoice at p
  rw [turn_columns,turn (residues s q P h.speed r),turn_phases] at p
  exact p

end LangtonsAnt.Basin.Tide
