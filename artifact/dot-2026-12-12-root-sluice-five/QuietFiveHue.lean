import QuietFiveAfter

/-!
# Only the first hue can hide an excursion in five transitions

For that hue the interior snapshots a+1,…,a+4 all have the
same actual count and the same profile load. Each other hue
is covered exactly throughout.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RangePower.Root.Phase (Hue hue)
open RankUnion (load mass Clear)
open RangePower.Root.Duo.HueClock (cycle)
noncomputable section

variable {s : State} {a i : Nat} {C : Hue}

theorem twice (s : State) (a : Nat) : hue (run s (a+4)).pos=tone s a := by
  rw [run_add,cycle]
  rfl

theorem interior (s : State) (a : Nat) : Clear s (tone s a) (a+1) (a+4) := by
  intro u hu hv hh
  have := HueArea.phase (i:=u) (j:=a) hh
  omega

theorem constant (s : State) (ha : a<i) (hz : i<a+5) :
    mass s (tone s a) i=mass s (tone s a) (a+1) ∧
    load s (samples s a) (tone s a) i=load s (samples s a) (tone s a) (a+1) := by
  have hc : Clear s (tone s a) (a+1) i := fun u hu hv => interior s a u hu (by omega)
  exact ⟨(RankUnion.steady ha hc).symm,(RankUnion.stays (valid _ _) ha hc).symm⟩

theorem other_side (ha : a≤i) (hz : i≤a+5) (hne : C≠tone s a) :
    Clear s C a i ∨ Clear s C i (a+5) := by
  by_cases hh : Clear s C a i
  · exact Or.inl hh
  right
  intro v hv hw hx
  apply hh
  intro u hu ht he
  have hn : u≠a := by
    rintro rfl
    exact hne he.symm
  have := HueArea.phase (he.trans hx.symm)
  omega

theorem other (ha : a≤i) (hz : i≤a+5) (hne : C≠tone s a) :
    load s (samples s a) C i=mass s C i := by
  rcases other_side ha hz hne with hc|hc
  · rw [←RankUnion.stays (valid _ _) ha hc,←RankUnion.steady ha hc,left]
  rw [RankUnion.stays (valid _ _) hz hc,RankUnion.steady hz hc,right]

theorem lips (s : State) (a : Nat) :
    let C := tone s a
    let L := load s (samples s a) C (a+1)
    mass s C a≤L+1 ∧ mass s C (a+5)≤L+1 := by
  have hl := (RankUnion.load_lip (valid s a) (tone s a) a).1
  have hr := (RankUnion.load_lip (valid s a) (tone s a) (a+4)).2
  rw [left] at hl
  rw [show a+4+1=a+5 by omega,right,
    RankUnion.stays (valid _ _) (by omega : a+1≤a+4) (interior s a) |>.symm] at hr
  unfold RankUnion.allowance at hl hr
  dsimp only
  constructor
  · split at hl <;> omega
  split at hr <;> omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankFive
