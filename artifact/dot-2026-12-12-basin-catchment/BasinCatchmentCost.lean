import BasinCatchmentTurn

/-!
# Wall and density costs

A, Z and R are the *actual* counts of wall phases, matching peaks
and cyclic starts, respectively. B is the count in the four ranks.
The 26/3 bound uses both sides of a kink at three columns per run.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

structure Cost (k A Z R B U : Nat) : Prop where
  halo : 2*(A+Z+R)≤B
  price : 8*A+2*R+2*U≤B
  dense : 9*A≤B+R
  space : 10*A≤B+k
  basic : 26*A≤3*B
  equality : 26*A=3*B ↔ A=3*R ∧ Z=3*A ∧ B=2*(A+Z+R)

variable {lo : Int}

def Meter (s : State) (q : Bool) (P k : Nat) (r d lo : Int) :=
  Cost k (phases s q P r 0).length (Lagoon.matching s q P k r d).length
    (starts k (columns s q P k r)).length (phases s q P lo 3).length
    (Aqueduct.premium k (columns s q P k r))

theorem cost (b : Account s q P k r d lo) (t : Aqueduct.WallCost s q P k r d) :
    Meter s q P k r d lo := by
  have a := t.cost.size
  have h := t.cost.starts
  have z := t.cost.space
  unfold Account at b
  exact ⟨b,by omega,by omega,by omega,by omega,by omega⟩

theorem triples {v : List Nat} (h : ∀ m, m∈v → m≤3) (e : v.sum=3*v.length) :
    ∀ m, m∈v → m=3 := by
  have total (l : List Nat) (u : ∀ m, m∈l → m≤3) : l.sum≤3*l.length := by
    induction l with
    | nil => simp
    | cons n l ih =>
      have a := u n List.mem_cons_self
      have b := ih (fun m j => u m (List.mem_cons_of_mem n j))
      simp only [List.sum_cons,List.length_cons]
      omega
  induction v with
  | nil => simp
  | cons n v ih =>
    have u : ∀ m, m∈v → m≤3 := fun m j => h m (List.mem_cons_of_mem n j)
    have a := h n List.mem_cons_self
    have b := total v u
    simp only [List.sum_cons,List.length_cons] at e
    intro m j
    rcases List.mem_cons.mp j with rfl|z
    · omega
    exact ih u (by omega) m z

theorem rigidity (w : Wall s q P k r lo) (t : Aqueduct.WallCost s q P k r d)
    (b : Meter s q P k r d lo)
    (e : 26*(phases s q P r 0).length=3*(phases s q P lo 3).length) :
    ¬Full k (columns s q P k r) ∧
    ∀ c, c∈starts k (columns s q P k r) →
      extent k (columns s q P k r) c=3 ∧ (Strand.bill s q P k r d c 3).length=9 := by
  obtain ⟨a,z,_⟩ := b.equality.mp e
  obtain ⟨g,j⟩ := t.equality.mp z
  unfold Wall at w
  have length : (widths k (columns s q P k r)).sum=3*(widths k (columns s q P k r)).length := by
    rw [Shoal.total w.valid w.unique g,w.card,widths,List.length_map]
    exact a
  have u : ∀ m, m∈widths k (columns s q P k r) → m≤3 := by
    intro m h
    obtain ⟨c,p,rfl⟩ := List.mem_map.mp h
    exact (j c p).1
  refine ⟨g,?_⟩
  intro c h
  have v := triples u length _ (List.mem_map.mpr ⟨c,h,rfl⟩)
  have p := (j c h).2
  unfold share at p
  rw [v] at p
  exact ⟨v,p⟩

end LangtonsAnt.Basin.Catchment
