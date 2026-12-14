import FoldClock

/-!
# At most m inputs per translated tail

A common target is arbitrary; its past, phase and board need not be
shared. Each successful list mapping to this target has a horizontal
offset modulo the panel width m. Equal residues force equal lists.
The counting statement requires no chosen canonical phase and applies
even to successful inputs outside the lower-traffic quota.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Represents (v : Point) (P : Nat) (s : State) (l : List Int) : Prop :=
  test v P l=true ∧ ∃ i j w, Synced (seed P l) s i j w

def AtResidue (v : Point) (P : Nat) (s : State) (l : List Int) (a : Nat) : Prop :=
  test v P l=true ∧ ∃ i j w, Synced (seed P l) s i j w ∧ w.1%v.1=(a:Int)

variable {s u q : State} {v w w' : Point} {i j i' j' P a t : Nat} {l r : List Int}

theorem Synced.join (h : Synced u s i j w) (h' : Synced q s i' j' w') :
    Synced u q (i+j') (i'+j) (subPoint w w') := by
  intro n
  obtain ⟨hp,hd⟩ := h (j'+n)
  obtain ⟨hp',hd'⟩ := h' (j+n)
  rw [show j'+(j+n)=j+(j'+n) by omega] at hp' hd'
  rw [Nat.add_assoc,Nat.add_assoc,hp,hp',hd,hd']
  refine ⟨?_,rfl⟩
  apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega

theorem Reference.represents (h : Reference s t w (seed P l)) (ht : test v P l=true) :
    Represents v P s l := by
  refine ⟨ht,0,t,negPoint w,?_⟩
  intro n
  obtain ⟨⟨hp,hd,_⟩,_⟩ := h n
  rw [Nat.zero_add,hp,hd]
  refine ⟨?_,rfl⟩
  apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega

theorem Represents.residue (h : Represents v P s l) : ∃ a, AtResidue v P s l a := by
  obtain ⟨ht,i,j,w,hs⟩ := h
  have hm := (test_positive ht).1
  exact ⟨(w.1%v.1).toNat,ht,i,j,w,hs,
    (Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hm))).symm⟩

theorem AtResidue.strict (h : AtResidue v P s l a) : a<v.1.toNat := by
  obtain ⟨ht,_,_,w,_,hw⟩ := h
  have := Int.emod_lt_of_pos w.1 (test_positive ht).1
  omega

theorem AtResidue.unique (h : AtResidue v P s l a)
    (h' : AtResidue v P s r a) : l=r := by
  obtain ⟨hl,_,_,w,hs,hw⟩ := h
  obtain ⟨hr,_,_,w',hs',hw'⟩ := h'
  have hd : v.1 ∣ w.1-w'.1 := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hw.trans hw'.symm))
  obtain ⟨z,hz⟩ := hd
  rw [Int.mul_comm v.1 z] at hz
  exact ((hs.join hs').rigid hl hr hz).1

/-- Any family of distinct successful lists whose synthesized
trajectories agree, after possibly different time and space shifts,
with one common target has cardinality at most the panel width. -/
theorem class_bound {L : List (List Int)} (hd : L.Nodup)
    (h : ∀ l, l∈L → Represents v P s l) : L.length≤v.1.toNat := by
  have ex (l : List Int) : ∃ a, l∈L → AtResidue v P s l a := by
    by_cases hl : l∈L
    · obtain ⟨a,ha⟩ := (h l hl).residue
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun hh => (hl hh).elim⟩
  let f := fun l => Classical.choose (ex l)
  have hf (l : List Int) (hl : l∈L) : AtResidue v P s l (f l) := Classical.choose_spec (ex l) hl
  have hd' : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hd
    intro l r hl hr hne he
    have hr' := hf r hr
    change f l=f r at he
    rw [←he] at hr'
    exact hne ((hf l hl).unique hr')
  have hsub : L.map f ⊆ List.range v.1.toNat := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hf l hl).strict
  have hu := hd'.length_le_of_subset hsub
  rwa [List.length_map,List.length_range] at hu

#print axioms Reference.represents
#print axioms AtResidue.unique
#print axioms class_bound

end LangtonsAnt.FreshPieces.Fold
