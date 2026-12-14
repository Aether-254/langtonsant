import FoldPhase

/-!
# Exact class of successful lists for a common cyclic read word

For a fixed period and drift, iterating the one-column map through
one panel enumerates the full class of lists whose seeds agree up to
a translated tail. Equivalently, these are exactly the lists giving
a cyclic phase of the same read word. Repetitions are allowed at this
stage; the period is not assumed least.
-/

namespace LangtonsAnt.FreshPieces.Fold

def orbit (v : Point) (P : Nat) (l : List Int) : List (List Int) :=
  (List.range v.1.toNat).map (climb P l)

variable {v w : Point} {P n t : Nat} {l r : List Int}

theorem orbit_length (v : Point) (P : Nat) (l : List Int) :
    (orbit v P l).length=v.1.toNat := by rw [orbit,List.length_map,List.length_range]

theorem orbit_mem : r∈orbit v P l ↔ ∃ i, i<v.1.toNat ∧ climb P l i=r := by
  simp only [orbit,List.mem_map,List.mem_range]

theorem Represents.in_orbit (h : Represents v P (seed P l) r) (hl : test v P l=true) :
    r∈orbit v P l := by
  obtain ⟨hr,i,j,w,hs⟩ := h
  have hm := (test_positive hl).1
  let a := (-w.1)%v.1
  let n := a.toNat
  have h₀ : 0≤a := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have h₁ : a<v.1 := Int.emod_lt_of_pos _ hm
  have hn : (n:Int)=a := Int.toNat_of_nonneg h₀
  have hc := test_elapsed_reference hl n
  have hg : Synced (seed P (climb P l n)) (seed P l) 0 (elapsed P l n)
      (negPoint (n,winding P l n)) := by
    intro k
    obtain ⟨⟨hp,hd,_⟩,_⟩ := hc k
    rw [Nat.zero_add,hp,hd]
    refine ⟨?_,rfl⟩
    apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
  have hz : (subPoint w (negPoint (n,winding P l n))).1= -((-w.1)/v.1)*v.1 := by
    have hu : a+v.1*((-w.1)/v.1)= -w.1 := Int.emod_add_mul_ediv _ _
    rw [Int.neg_mul,Int.mul_comm]
    simp only [subPoint,negPoint]
    omega
  have he := ((hs.join hg).rigid hr (test_climb hl n).1 hz).1
  exact orbit_mem.mpr ⟨n,by omega,he.symm⟩

theorem orbit_iff_represents (hl : test v P l=true) :
    r∈orbit v P l ↔ Represents v P (seed P l) r := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := orbit_mem.mp h
    exact (test_elapsed_reference hl i).represents (test_climb hl i).1
  · intro h
    exact h.in_orbit hl

theorem climb_cycle (hl : test v P l=true) (hn : n<v.1.toNat) :
    cycle P (readColor (seed P l)) (climb P l n)=true := by
  have ht := test_elapsed_strict hl hn
  rw [test_elapsed hl] at ht
  have hr := test_elapsed_reference hl n
  apply cycle_iff.mpr
  by_cases hz : elapsed P l n=0
  · refine ⟨0,(test_positive hl).2,?_⟩
    intro i _
    rw [Nat.zero_add,←(hr i).2,hz,Nat.zero_add]
  · refine ⟨P-elapsed P l n,by omega,?_⟩
    intro i _
    rw [←(hr _).2,show elapsed P l n+(P-elapsed P l n+i)=i+P by omega]
    exact (test_highway hl).reads_periodic (Nat.zero_le _)

theorem orbit_iff_cycle (hl : test v P l=true) :
    r∈orbit v P l ↔ test v P r=true ∧ cycle P (readColor (seed P l)) r=true := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := orbit_mem.mp h
    exact ⟨(test_climb hl i).1,climb_cycle hl hi⟩
  · rintro ⟨hr,hc⟩
    have h₀ : cycle P (readColor (seed P l)) l=true := by
      refine cycle_iff.mpr ⟨0,(test_positive hl).2,?_⟩
      intro i _
      rw [Nat.zero_add]
    exact (same_cycle_represents hr hl hc h₀).in_orbit hl

#print axioms Represents.in_orbit
#print axioms orbit_iff_represents
#print axioms orbit_iff_cycle

end LangtonsAnt.FreshPieces.Fold
