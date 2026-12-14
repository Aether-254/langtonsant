import FoldRoster
import MidPeriodCases

namespace LangtonsAnt.FreshPieces.Fold

def launch104 : List Int := [4,0,0,2,4,4,8,2,4]

/-- A small literal seed-construction witness. The finite checker
proves acceptance without assuming the exploratory simulation. -/
theorem accepts_launch104 : accepts (2,2) 104 launch104=true := by
  decide +kernel

theorem exact_seed104 :
    FiniteSupport (seed 104 launch104).board ∧
      EasternTile (seed 104 launch104) 0 104 (2,2) ∧
      HighwayFrom (seed 104 launch104) 0 104 (2,2) := by
  have ht : test (2,2) 104 launch104=true :=
    (Bool.and_eq_true_iff.mp accepts_launch104).2
  exact ⟨seed_finite 104 launch104,test_tile ht,test_highway ht⟩

/-- The exact executable roster at 104 contains all four signed
diagonal displacements and no others. This is a membership theorem,
so it need not run the unrestricted positive search. -/
theorem roster104_exact {v : Point} :
    v∈periodRoster 104 ↔ DiagonalDrift v := by
  constructor
  · intro h
    obtain ⟨hp,s,T,hf,hh⟩ := periodRoster_exact.mp h
    rcases MidPeriod.shape_below_148 hf hp (by decide) hh with h|h
    · exact h.1
    · omega
  · intro h
    obtain ⟨x,y⟩ := v
    obtain ⟨hx,hy⟩ := h
    dsimp only at hx hy
    have hr : ∃ r : Direction, rotatePoint r (2,2)=(x,y) := by
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
      · exact ⟨.north,rfl⟩
      · exact ⟨.east,rfl⟩
      · exact ⟨.west,rfl⟩
      · exact ⟨.south,rfl⟩
    obtain ⟨r,hr⟩ := hr
    rw [←hr]
    obtain ⟨hf,_,hh⟩ := exact_seed104
    exact periodRoster_time_zero.mpr ⟨by decide,_,finiteSupport_rotate hf r,hh.rotate r⟩

#print axioms accepts_launch104
#print axioms exact_seed104
#print axioms roster104_exact
end LangtonsAnt.FreshPieces.Fold
