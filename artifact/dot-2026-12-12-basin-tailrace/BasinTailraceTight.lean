import BasinTailraceCost

/-!
# Necessary restrictions if the bound is attained

Counting the runs of length five by J, the identity for A is
A=3R+2J. This includes the empty case and does not construct
a nonempty equality example.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def fives (k : Nat) (l : List Int) :=
  (starts k l).filter fun c => decide (extent k l c=5)

theorem Trim.empty (a : 0<k) (h : Trim s q P k r d) :
    alone k (columns s q P k r)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨g,p⟩ := List.mem_filter.mp hc
  have e := (isolated (maximal (residues s q P a r) g)).mpr (of_decide_eq_true p)
  have t := h c g
  unfold credit Close at t
  omega

theorem sizes (h : Trim s q P k r d) (v : List Int)
    (u : v⊆starts k (columns s q P k r)) :
    (v.map (extent k (columns s q P k r))).sum=3*v.length+
      2*(v.filter fun c => decide (extent k (columns s q P k r) c=5)).length := by
  induction v with
  | nil => simp
  | cons c v ih =>
    have t := h c (u List.mem_cons_self)
    unfold credit Close at t
    have e := ih (fun _ j => u (List.mem_cons_of_mem _ j))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,decide_eq_true_eq]
    split
    · rw [List.length_cons];omega
    omega

theorem WallCost.tight {lo : Int} (z : WallCost s q P k r d lo)
    (a : 0<k) (w : Wall s q P k r lo)
    (e : 9*(phases s q P r 0).length=(phases s q P lo 3).length) :
    let A := (phases s q P r 0).length
    let Z := (Lagoon.matching s q P k r d).length
    let R := (starts k (columns s q P k r)).length
    let J := (fives k (columns s q P k r)).length
    alone k (columns s q P k r)=[] ∧
      A=3*R+2*J ∧ Z=9*R+7*J ∧ 6*A≤5*k := by
  obtain ⟨g,h,b⟩ := z.equality e
  have t := h.empty a
  rw [t,List.length_nil] at b
  unfold Wall at w
  have s0 := sizes h _ (fun _ y => y)
  have u : (phases s q P r 0).length=3*(starts k (columns s q P k r)).length+
      2*(fives k (columns s q P k r)).length := by
    rw [←w.card,←Shoal.total w.valid w.unique g]
    exact s0
  have l : (fives k (columns s q P k r)).length≤
      (starts k (columns s q P k r)).length := List.length_filter_le _ _
  have f := w.space
  exact ⟨t,u,by omega,by omega⟩

end LangtonsAnt.Basin.Tailrace
