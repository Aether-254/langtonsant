import TwinProof

/-!
# Period-free paired charges for full drift (2,−2)

For width at least eighteen, the nine outer cuts from each side are
disjoint, and every intervening pair of cuts costs at least four.
The only remaining precondition is the finite checked search on the
two local clocks.
-/
namespace LangtonsAnt.RankPorts.TwinWall
def charge (P : Nat) (r : Nat → Bool) (s : Bool) (n : Nat) :=
  (List.range P).countP fun i =>
    decide (heightAt P r s i < n ∧ heightAt P r s i < heightAt P r s (i+1))

theorem Word.mass_charge (w : Word) (s : Bool) (n : Nat) :
    w.mass s n = charge w.P w.read s n := by
  symm
  unfold charge Word.mass Word.cost
  apply split_count
  intro i _
  change (if decide (w.height s i < n ∧ w.height s i < w.height s (i+1))
          then 1 else 0) = _
  rw [Word.height_step]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Word.heads_iff]
  cases parity (layer (wordPos w.read i)) <;>
    by_cases ht : w.height s i < n <;> by_cases hx : beta w.read i = s <;>
    simp [ht,hx] <;> omega

variable {P : Nat} {r : Nat → Bool}

theorem choose (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (s : Bool) (n : Nat) (hw : (n : Int) ≤ layerWidth P r) :
    ∃ w : Word, w.P = P ∧ w.read = r ∧ w.side = s ∧ w.depth = n ∧ w.horizon = WideSight.horizon := by
  obtain ⟨j,hj,hj'⟩ : ∃ j, j < P ∧ (n : Int) ≤ heightAt P r s j := by
    unfold layerWidth at hw
    cases s
    · obtain ⟨j,hj,he⟩ := exists_topLayer_phase (w:=r) h.period_pos
      exact ⟨j,hj,by simp [heightAt,he];omega⟩
    · obtain ⟨j,hj,he⟩ := exists_botLayer_phase (w:=r) h.period_pos
      exact ⟨j,hj,by simp [heightAt,he];omega⟩
  exact ⟨⟨P,r,h,hd,s,n,j,hj,hj',WideSight.horizon⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem charge_lower {q : Probe} (hv : q.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : (q.depth : Int) ≤ layerWidth P r) (hp : 0 < q.depth)
    (hc : q.cap ≤ 38) (hb : 4*q.cap + 6 ≤ 132 + 2*q.depth) :
    q.cap < charge P r q.side q.depth := by
  obtain ⟨w,rfl,rfl,hs,he,hH⟩ := choose h hd q.side q.depth hw
  rw [← w.mass_charge]
  by_cases hq : w.mass q.side q.depth ≤ q.cap
  · apply Probe.excluded hv hH hs.symm he.symm _ hp
    apply w.trimmed_of_mass (by omega)
    · rw [hs,he];omega
    · rw [hs,he,hH];change _ ≤ 132 + _;omega
  · omega

theorem upper_nine_of_check (hv : upperWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 9 ≤ layerWidth P r) : 32 ≤ charge P r true 9 :=
  charge_lower (q:=upper) hv h hd hw (by decide) (by decide) (by decide)

theorem lower_nine_of_check (hv : lowerWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 9 ≤ layerWidth P r) : 37 ≤ charge P r false 9 :=
  charge_lower (q:=lower) hv h hd hw (by decide) (by decide) (by decide)

/-- The loss of two units on the right is recovered at odd endpoints.
    The span is even, so depth from either end has the same parity. -/
theorem paired_budget (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {d n : Nat} (hw : (d : Int)+n ≤ layerWidth P r) :
    2*(charge P r true d + charge P r false n +
      2*((layerWidth P r).toNat-(d+n)) + d%2 + n%2) ≤ P+4 := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true d (by omega)
  have hy : d+n ≤ w.span := by unfold Word.span;omega
  have hg := w.mass_gap_sharp false (show n ≤ w.span-d by omega) (by omega)
  have hm := w.split_mass true (show d+(w.span-d)=w.span by omega)
  simp only [Bool.not_true] at hm
  rw [← w.mass_charge,← w.mass_charge]
  change 2*(w.mass true d + w.mass false n + 2*(w.span-(d+n)) + d%2 + n%2) ≤ w.P+4
  have := w.span_even
  omega

theorem wide_of_check (ht : upperWork.good) (hb : lowerWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 4*layerWidth P r + 68 ≤ (P : Int) := by
  have := paired_budget h hd (d:=9) (n:=9) (by omega)
  have := upper_nine_of_check ht h hd (by omega)
  have := lower_nine_of_check hb h hd (by omega)
  have := TwoCellDiagonal.period_mod_four_eq_zero h hd
  omega

theorem wide_or_small (ht : upperWork.good) (hb : lowerWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    4*layerWidth P r + 68 ≤ (P : Int) ∨ layerWidth P r ≤ 16 := by
  by_cases hw : 18 ≤ layerWidth P r
  · exact Or.inl (wide_of_check ht hb h hd hw)
  · have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
    exact Or.inr (by omega)

end LangtonsAnt.RankPorts.TwinWall
