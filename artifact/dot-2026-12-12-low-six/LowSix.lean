import LowExtreme
import LowFirstGuard
import LowFive

/-!
# A six-mark excess over standard reversed cores

The theorem is conditional on the *comparison core* only, not the
actual trajectory. A cofinal cluster whose reversed core is eventually
standard must leave at least six marks beyond the persistent marks.
The black floor six follows from the single-cell theorem statement.
-/
namespace LangtonsAnt.LowBlack
open TraceHull BoardTrace

namespace Cluster
variable {s : State} {k : Nat}

theorem guarded_deficit (c : Cluster s k) (hf : FiniteSupport s.board)
    (he : CornerEscape (back c.core)) {T : Nat} (hg : Guard (back c.core) T) :
    c.marks.length + 6 ≤ k := by
  apply Nat.le_of_not_lt
  intro hl
  have hk : k ≤ c.marks.length + 5 := by omega
  obtain ⟨R,hR⟩ := c.fenced hf
  obtain ⟨xs,hx⟩ := hf
  let near := (back s).pos :: (back c.core).pos :: c.pos :: xs
  obtain ⟨A,hA⟩ := radius_list near
  let B := A+R
  have hr : R ≤ B := by dsimp only [B];omega
  have ha : A ≤ B := by dsimp only [B];omega
  have hc : ∀ b, (coord b c.pos).natAbs ≤ B := by
    have := hA c.pos (by simp [near])
    intro b
    cases b <;> simp [coord] <;> omega
  obtain ⟨J,hJ⟩ := he B
  obtain ⟨U,hU⟩ := c.first_reversed ⟨xs,hx⟩ (T+J)
  obtain ⟨V,hV⟩ := c.late_halo B
  obtain ⟨n,hn,hs⟩ := c.often (U+V)
  obtain ⟨i,hi,hin,hi'⟩ := hU n (by omega) hs
  let p := (run (back c.core) i).pos
  have hp : Outside B p := hJ i (by omega)
  have hb : (run s n).board p = true := hi'.black
  obtain ⟨ys,_,hy⟩ := c.small n hs
  obtain ⟨D,hD⟩ := radius_list ys
  let M := A+D
  have hn' (z : Point) (hz : z ∈ near) : Box p (oppositeEnd p M) z := by
    have := hA z hz
    refine Inward.box (B := B) ?_ hp ?_ ?_
    · apply inward_small <;> omega
    · dsimp only [M];omega
    · dsimp only [M];omega
  apply hg.obstruction (q := oppositeEnd p M) hi' (by omega) hin
  intro z hz
  rw [back_run] at hz
  rcases hz with hz | hz | hz
  · have hpos : (back (run s n)).pos = (back c.core).pos := hi'.pos
    exact hn' z (by simp [near,hz,hpos])
  · exact hn' z (by simp [near,hz])
  · change (run s n).board z ≠ s.board z at hz
    by_cases hm : (run s n).board z = true
    · have hv := (hV n (by omega) hs).inward hR hr hc hs hk hb hm
      have := hD z (hy z hm)
      apply hv.box hp <;> dsimp only [M] <;> omega
    · have h₀ : s.board z = true := by
        cases ht : s.board z <;> cases ht' : (run s n).board z <;> simp [ht,ht'] at hz hm ⊢
      exact hn' z (by simp [near,hx z h₀])

theorem standard_deficit (c : Cluster s k) (hf : FiniteSupport s.board)
    (he : EventuallyStandard (back c.core)) : c.marks.length + 6 ≤ k := by
  obtain ⟨T,hT⟩ := standard_guard he
  exact c.guarded_deficit hf (standard_corner he) hT

theorem empty_six (c : Cluster s k) (hf : FiniteSupport s.board) (he : c.marks = []) :
    6 ≤ k := by
  have hh : c.core = whiteAt c.pos c.dir := by simp [core,whiteAt,he]
  have hw : EventuallyStandard (back c.core) := by
    rw [hh]
    let p := (back c.core).pos
    let d := (back c.core).dir
    exact ⟨12080,_,diagonal_rotated_southwest d,whiteAt_standard p d⟩
  have := c.standard_deficit hf hw
  omega

/-- Every five-mark cluster must have a singleton persistent core, and
its reversed run cannot be eventually standard. -/
theorem singleton_obstruction (c : Cluster s 5) (hf : FiniteSupport s.board) :
    ∃ q, c.marks = [q] ∧ ¬ EventuallyStandard (back c.core) := by
  have hl := Hamming.cluster_four c
  cases hm : c.marks with
  | nil => have := c.empty_six hf hm;omega
  | cons q qs =>
    rw [hm,List.length_cons] at hl
    have hq : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst qs
    exact ⟨q,rfl,fun hs => by have := c.standard_deficit hf hs;omega⟩

end Cluster

theorem eventual_six_of_single (s : State)
    (h : ∀ p d q, EventuallyStandard (one p d q)) : Floor s 6 := by
  by_cases hf : FiniteSupport s.board
  · apply floor_of_no_cluster hf
    intro c
    obtain ⟨q,hq,hn⟩ := c.singleton_obstruction hf
    have hh : c.core = one c.pos c.dir q := by simp [Cluster.core,one,hq]
    apply hn
    rw [hh]
    exact h (back c.core).pos (back c.core).dir q
  · exact ⟨0,fun n _ xs hx => Nat.lt_of_not_le fun hl =>
      hf (finite_of_few (n := n) (k := 5) ⟨xs,hl,hx⟩)⟩

end LangtonsAnt.LowBlack
