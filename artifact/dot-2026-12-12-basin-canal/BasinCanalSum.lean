import BasinCanalPool

/-!
# Summing the two odd budgets on the same disjoint phase list

The first budget uses actual matching peak phases; the second
keeps the extra signed charge when the saturated residue needs it.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

theorem peaks (a : Line s q x r m) (h : 1≤m) :
    Row s q (x+1) (r+2) m (Aqueduct.charge m) := by
  by_cases e : m=1
  · subst m;exact a.single
  by_cases f : m=2
  · subst m;exact Cistern.six a
  rw [Aqueduct.correction h,ite_eq_right (show ¬m≤2 by omega),Nat.add_zero]
  exact Dike.high (Mill.runOf a) h

theorem each (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : c∈starts k (columns s q P k r)) :
    let m := extent k (columns s q P k r) c
    let n := (share s q P k r 1 c).length
    let j := (bucket s q P k r c).length
    m+n+3 ≤ j + (if (c+1)%(k:Int)∉columns s q P k r then 1 else 0) ∧
    Mill.rate m ≤ m+n+j := by
  have v := maximal (residues s q P h.speed r) u
  obtain ⟨x,e,b,p⟩ := Tailrace.lift h hc t v
  obtain ⟨n,g,w,y⟩ := price b v.pos p (Strand.projected h (Nat.le_of_lt v.short) e (peaks b v.pos))
  have r0 := projected h e rfl v.short g
  simp only [isolated v] at w
  dsimp only [share]
  omega

theorem sums (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    let m := v.map (extent k (columns s q P k r))
    let n := (v.flatMap (share s q P k r 1)).length
    let j := (v.flatMap (bucket s q P k r)).length
    m.sum+n+3*v.length ≤ j+
      (v.filter fun c => decide ((c+1)%(k:Int)∉columns s q P k r)).length ∧
    (m.map Mill.rate).sum ≤ m.sum+n+j := by
  induction v with
  | nil => simp
  | cons c v ih =>
    have b := each h hc t (u (List.mem_cons_self (a:=c)))
    have g := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,List.filter_cons,decide_eq_true_eq]
    split
    · rename_i e
      simp only [ite_eq_left e] at b
      rw [List.length_cons]
      omega
    rename_i e
    simp only [ite_eq_right e] at b
    omega

end LangtonsAnt.Basin.Canal
