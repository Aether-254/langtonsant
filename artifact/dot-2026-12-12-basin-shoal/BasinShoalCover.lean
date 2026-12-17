import BasinShoalSpan

/-!
# A proper subset of a finite residue circle is a disjoint union of runs

Search backward from a selected column to the first gap.
For disjointness, any overlap with unequal offsets would place
the predecessor of a start inside the other run.
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

theorem cover (h : Residues k l) (g : ¬Full k l) (v : x∈l) :
    ∃ c, c∈starts k l ∧ slots k c (extent k l c) x := by
  have b := h x v
  have x0 := Int.emod_eq_of_lt b.1 b.2
  simp only [Full,Classical.not_forall] at g
  obtain ⟨y,yl,yh,ny⟩ := g
  let F := fun j : Nat => (x-1-j)%(k:Int)∉l
  have some : ∃ j, F j := by
    refine ⟨((x-1-y)%(k:Int)).toNat,?_⟩
    unfold F
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.sub_emod _ (_%_),
      Int.emod_emod,←Int.sub_emod,show x-1-(x-1-y)=y by omega,Int.emod_eq_of_lt yl yh]
    exact ny
  obtain ⟨a,p,u⟩ := exists_first_nat F some
  have seen (i : Nat) (t : i≤a) : (x-i)%(k:Int)∈l := by
    cases i with
    | zero => simpa only [Int.natCast_zero,Int.sub_zero,x0] using v
    | succ i =>
      apply Classical.byContradiction
      intro e
      apply u i (by omega)
      unfold F
      rw [show x-1-i=x-↑(i+1:Nat) by omega]
      exact e
  let c := (x-a)%(k:Int)
  have start : c∈starts k l := by
    apply start_mem.mpr
    refine ⟨seen a (Nat.le_refl _),?_⟩
    unfold c
    rw [prior_reduce,prior,show x-a-1=x-1-a by omega]
    exact p
  have t := maximal h start
  have z : a<extent k l c := by
    apply Nat.lt_of_not_ge
    intro f
    have w := seen (a-extent k l c) (by omega)
    apply t.gap
    change ((x-a)%(k:Int)+↑(extent k l c))%(k:Int)∈l
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,
      show x-a+↑(extent k l c)=x-↑(a-extent k l c : Nat) by omega]
    exact w
  refine ⟨c,start,(Strand.window _ _ (Nat.le_of_lt t.short) (by omega)).mpr
    ⟨c+a,by omega,by omega,?_⟩⟩
  unfold c
  rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show x-a+a=x by omega]

theorem Maximal.disjoint (h : Residues k l) (u : Maximal k l c m)
    (v : Maximal k l d n) (a : slots k c m x) (b : slots k d n x) : c=d := by
  have t := u.short
  obtain ⟨i,li,hi,e⟩ := (Strand.window _ _ (Nat.le_of_lt t) (by omega)).mp a
  obtain ⟨j,lj,hj,f⟩ := (Strand.window _ _ (Nat.le_of_lt v.short) (by omega)).mp b
  have rel := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (e.trans f.symm)
  rcases Int.lt_trichotomy (i-c) (j-d) with w|w|w
  · have p := v.slab (j-(i-c)-1) (by omega) (by omega)
    apply False.elim
    apply (start_mem.mp u.first).2
    have eq : prior k c=(j-(i-c)-1)%(k:Int) := by
      rw [prior,Int.emod_eq_emod_iff_emod_sub_eq_zero,show c-1-(j-(i-c)-1)=i-j by omega]
      exact rel
    rw [eq]
    exact p
  · have eq : c%(k:Int)=d%(k:Int) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show c-d=i-j by omega]
      exact rel
    have p := h c (start_mem.mp u.first).1
    have z := h d (start_mem.mp v.first).1
    rwa [Int.emod_eq_of_lt p.1 p.2,Int.emod_eq_of_lt z.1 z.2] at eq
  have p := u.slab (i-(j-d)-1) (by omega) (by omega)
  apply False.elim
  apply (start_mem.mp v.first).2
  have eq : (i-(j-d)-1)%(k:Int)=prior k d := by
    rw [prior,Int.emod_eq_emod_iff_emod_sub_eq_zero,show i-(j-d)-1-(d-1)=i-j by omega]
    exact rel
  rw [←eq]
  exact p

end LangtonsAnt.Basin.Shoal
