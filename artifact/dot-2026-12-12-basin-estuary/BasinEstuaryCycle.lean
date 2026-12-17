import BasinEstuaryCongruence

/-!
# Counting starts on a circle of k columns

A start has an unoccupied immediate predecessor. Thus the full
circle, like the empty circle, has no start; it is not assigned an
artificial start at the cut.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

def prior (k : Nat) (x : Int) := (x-1)%(k:Int)

def starts (k : Nat) (l : List Int) := l.filter fun x => decide (prior k x ∉ l)
def linked (k : Nat) (l : List Int) (x : Int) := !(decide (prior k x ∉ l))
def ties (k : Nat) (l : List Int) := l.filter (linked k l)

def Residues (k : Nat) (l : List Int) := ∀ x, x∈l → 0≤x ∧ x<(k:Int)
def Full (k : Nat) (l : List Int) := ∀ x : Int, 0≤x → x<k → x∈l

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem start_mem : x∈starts k l ↔ x∈l ∧ prior k x ∉ l := by
  simp only [starts,List.mem_filter,decide_eq_true_eq]

theorem connected : linked k l x=true ↔ prior k x∈l := by
  simp [linked]

theorem lengths (k : Nat) (l : List Int) :
    (starts k l).length+(ties k l).length=l.length := by
  have h := (List.filter_append_perm (fun x => decide (prior k x ∉ l)) l).length_eq
  rw [List.length_append] at h
  exact h

theorem prior_reduce (x : Int) (k : Nat) : prior k (x%(k:Int))=prior k x := by
  unfold prior
  rw [Int.sub_emod (x%(k:Int)),Int.emod_emod,←Int.sub_emod]

theorem residues (s : State) (q : Bool) (P : Nat) (a : 0<k) (r : Int) :
    Residues k (columns s q P k r) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem Residues.prior_inj (h : Residues k l) (u : x∈l) (v : y∈l)
    (e : prior k x=prior k y) : x=y := by
  have t : x%(k:Int)=y%(k:Int) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show x-y=x-1-(y-1) by omega]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
  rw [Int.emod_eq_of_lt (h _ u).1 (h _ u).2,Int.emod_eq_of_lt (h _ v).1 (h _ v).2] at t
  exact t

theorem Residues.sum (h : Residues k l) (a : 0<k) (u : l.Nodup) :
    l.length + (starts k l).length ≤ k := by
  have m : (l ++ (starts k l).map (prior k)).Nodup := by
    refine List.nodup_append.mpr ⟨u,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      have w : (starts k l).Nodup := u.sublist List.filter_sublist
      exact List.Pairwise.imp_of_mem
        (fun hx hy ne e => ne (h.prior_inj (start_mem.mp hx).1 (start_mem.mp hy).1 e)) w
    · intro x hx y hy e
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact (start_mem.mp ht).2 (e ▸ hx)
  have v : l ++ (starts k l).map (prior k) ⊆ (List.range k).map Int.ofNat := by
    intro x hx
    have lim : 0≤x ∧ x<(k:Int) := by
      rcases List.mem_append.mp hx with p|p
      · exact h _ p
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
      exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg lim.1⟩
  simpa only [List.length_append,List.length_map,List.length_range] using m.length_le_of_subset v

theorem Residues.zero (h : Residues k l) (a : 0<k) :
    (starts k l).length=0 ↔ l=[] ∨ Full k l := by
  constructor
  · intro z
    by_cases e : l=[]
    · exact .inl e
    have prev (x : Int) (p : x∈l) : prior k x∈l := by
      apply Classical.byContradiction
      intro n
      have b := start_mem.mpr (show x∈l ∧ prior k x∉l from ⟨p,n⟩)
      rw [List.eq_nil_of_length_eq_zero z] at b
      exact List.not_mem_nil b
    have down (x y : Int) (p : x∈l) (v : 0≤y) (w : y≤x) : y∈l := by
      have aux (d : Nat) (hd : x-y=d) : y∈l := by
        induction d generalizing x with
        | zero => rw [show y=x by omega];exact p
        | succ d ih =>
          have b := h _ p
          have t := prev _ p
          unfold prior at t
          rw [Int.emod_eq_of_lt (by omega) (by omega)] at t
          exact ih _ t (by omega) (by omega)
      exact aux (x-y).toNat (by omega)
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l e
    have c := prev 0 (down x 0 hx (by omega) (h _ hx).1)
    have wrap : prior k 0=(k:Int)-1 := by
      have g : ((0:Int)-1)%(k:Int)=((k:Int)-1)%(k:Int) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show 0-1-((k:Int)-1)= -(k:Int) by omega]
        simp
      exact g.trans (Int.emod_eq_of_lt (by omega) (by omega))
    rw [wrap] at c
    exact .inr (fun y v w => down _ _ c v (by omega))
  · rintro (rfl|f)
    · rfl
    rw [List.length_eq_zero_iff]
    apply List.filter_eq_nil_iff.mpr
    intro x _ n
    exact (of_decide_eq_true n) (f _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)))

end LangtonsAnt.Basin.Estuary
