import LowGuard
import TraceHull

/-!
# Endpoint obstruction to a late first contact at a rectangle corner

When the initial head and direction are fixed, the blank comparison
path cannot first encounter an obstacle late at one corner of a box
containing both endpoints and all their differing cells.
-/
namespace LangtonsAnt.LowBlack
open TraceHull

theorem trace_in_box {s : State} {n : Nat} {p q : Point}
    (h : ∀ z, Mark s (run s n) z → Box p q z) (j : Nat) (hj : j ≤ n) :
    Box p q (run s j).pos := by
  obtain ⟨a,_,hx,hy,ha⟩ := northeast s n j hj
  obtain ⟨b,_,hx',hy',hb⟩ := orthant s n j hj .south
  have h₁ := h _ ha
  have h₂ := h _ hb
  simp only [Box,AxisBox,rotatePoint] at hx' hy' h₁ h₂ ⊢
  omega

theorem no_corner_contact {s : State} {p q : Point} {d : Direction} {n i : Nat}
    (hp : s.pos = p) (hd : s.dir = d)
    (hc : FirstContact s.board (whiteAt p d) i)
    (hl : 12184 ≤ i) (hi : i < n)
    (h : ∀ z, Mark s (run s n) z → Box (run (whiteAt p d) i).pos q z) :
    False := by
  let u := whiteAt p d
  have hv : perturb s.board u = s := by simp [u,whiteAt,perturb,← hp,← hd]
  have ht (j : Nat) (hj : j ≤ i) : run s j = perturb s.board (run u j) := by
    have he := run_perturb_avoids s.board u j (fun t h => hc.2 t (by omega))
    rwa [hv] at he
  have hb : ∀ j ≤ i, Box (run u i).pos q (run u j).pos := by
    intro j hj
    have ha := trace_in_box h j (by omega)
    rw [ht j hj] at ha
    exact ha
  have hw : (run u i).board (run u i).pos = false := by
    apply untouched u i (run u i).pos
    intro j hj he
    have hg : s.board (run u j).pos = false := hc.2 j hj
    rw [he,hc.1] at hg
    contradiction
  have he : (run s (i+1)).pos = blackNext (run u i) := by
    rw [run_succ,ht i (Nat.le_refl _)]
    have hx : s.board (run u i).pos = true := hc.1
    simp only [step,perturb,hw,hx,blackNext,Bool.false_xor]
  apply white_guard p d hl hb
  change Box _ _ (blackNext (run u i))
  rw [← he]
  exact trace_in_box h (i+1) (by omega)

namespace Cluster
variable {s : State} {k : Nat}

/-- In an empty-core cluster the backward blocker may be required to
be the very first discrepancy, still arbitrarily far along the trace. -/
theorem first_behind (c : Cluster s k) (hf : FiniteSupport s.board) (he : c.marks = [])
    (J : Nat) :
    ∃ n, c.sel n ∧ ∃ i ≥ J, ∃ j ≥ J, j < n ∧
      (run s n).board (run c.core i).pos = true ∧
      FirstContact (run s n).board (back c.core) j := by
  obtain ⟨U,hU⟩ := c.stabilizes ((List.range J).map fun j => (run (back c.core) j).pos)
  obtain ⟨V,hV⟩ := c.blockers hf J
  obtain ⟨n,hn,hs⟩ := c.often (U+V)
  obtain ⟨i,hi,t,_,ht,ha,_,hb,_⟩ := hV n (by omega) hs
  rcases firstContact_or_never (run s n).board (back c.core) with ⟨j,hj⟩ | hnever
  · have hl : J ≤ j := by
      apply Nat.le_of_not_lt
      intro h
      have hg := hU n (by omega) hs _ (List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩)
      have hw : c.core.board (run (back c.core) j).pos = false := by simp [core,he]
      rw [hj.1,hw] at hg
      contradiction
    have hu : j ≤ t := by
      apply Nat.le_of_not_lt
      intro h
      have hg := hj.2 t h
      rw [hb] at hg
      contradiction
    exact ⟨n,hs,i,hi,j,hl,by omega,ha,hj⟩
  · have := hnever t
    rw [hb] at this
    contradiction

end Cluster
end LangtonsAnt.LowBlack
