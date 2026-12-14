import FoldCompass
import AxisTenSpeed

namespace LangtonsAnt.FreshPieces.Fold

def axes (m : Nat) : List Int :=
  (List.range (2*m+1)).map fun (i : Nat) => (i:Int)-m

theorem mem_axes {x : Int} {m : Nat} (h : x.natAbs≤m) : x∈axes m := by
  let i := (x+m).toNat
  have hi : (i:Int)=x+m := Int.toNat_of_nonneg (by omega)
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by omega⟩

def box (P : Nat) : List Point :=
  let xs := axes (P/42)
  xs.flatMap fun x => xs.map fun y => (x,y)

/-- Every actual drift lies inside the 42-clock's finite square. -/
theorem mem_box_of_highway {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) : v∈box P := by
  have hb := h.forty_two_mul_linf hf
  have hx : v.1.natAbs≤P/42 := by omega
  have hy : v.2.natAbs≤P/42 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨v.1,mem_axes hx,?_⟩
  exact List.mem_map.mpr ⟨v.2,mem_axes hy,Prod.ext rfl rfl⟩

/-- All and only displacements at the given positive period. -/
def periodRoster (P : Nat) : List Point :=
  (box P).filter fun v => possibleAll v P

theorem periodRoster_exact {P : Nat} {v : Point} :
    v∈periodRoster P ↔
      0<P ∧ ∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P v := by
  rw [periodRoster,List.mem_filter]
  constructor
  · intro h
    exact possibleAll_iff.mp h.2
  · intro h
    have ht := possibleAll_iff.mpr h
    obtain ⟨_,s,T,hf,hh⟩ := h
    exact ⟨mem_box_of_highway hh hf,ht⟩

theorem periodRoster_time_zero {P : Nat} {v : Point} :
    v∈periodRoster P ↔
      0<P ∧ ∃ s : State, FiniteSupport s.board ∧ HighwayFrom s 0 P v := by
  constructor
  · intro h
    exact possibleAll_iff_start.mp (List.mem_filter.mp h).2
  · rintro ⟨hp,s,hf,hh⟩
    exact periodRoster_exact.mpr ⟨hp,s,0,hf,hh⟩

#print axioms mem_axes
#print axioms mem_box_of_highway
#print axioms periodRoster_exact
#print axioms periodRoster_time_zero
end LangtonsAnt.FreshPieces.Fold
