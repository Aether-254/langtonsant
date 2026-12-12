import NotchCluster
import LowThirteen

/-!
# A thirteen-mark excess above any eventually standard reversed core

The trajectory itself need not be eventually standard. The hypothesis
concerns only the comparison formed by a cofinal cluster's persistent
marks and reverse pose. In particular a cap-thirteen counterexample
would require a singleton with a nonstandard reversed orbit.
-/
namespace LangtonsAnt.LowBlack
open VirginCorner Notch Caps

theorem Cluster.aligned_thirteen {s : State} {k T : Nat} {d : Direction} {p : Point}
    (c : Cluster s k) (hf : FiniteSupport s.board)
    (h : Aligned (back c.core) d p T) : c.marks.length+13 ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  let w := localState d p (back s)
  let u := localState d p (back c.core)
  have hw : FiniteSupport w.board := local_finite d p (s := back s) hf
  obtain ⟨xs,hx⟩ := hw
  let zs := w.pos :: (back w).pos :: u.pos :: (back u).pos :: localPoint d p c.pos ::
    (xs ++ c.marks.map (localPoint d p))
  obtain ⟨D,hD⟩ := radius_list zs
  let R := D+T+12080
  have hR (z : Point) (hz : z ∈ zs) : Small R z := by
    have := hD z hz
    unfold Small R;omega
  have hr : 12080 ≤ R := by unfold R;omega
  have hc : Small R (localPoint d p c.pos) := hR _ (by simp [zs])
  have hm (q : Point) (hq : q ∈ c.marks) : Small R (localPoint d p q) :=
    hR _ (by
      have hx : localPoint d p q ∈ c.marks.map (localPoint d p) := List.mem_map.mpr ⟨q,hq,rfl⟩
      simp only [zs,List.mem_cons,List.mem_append,hx,or_true])
  obtain ⟨J,_,hJ⟩ := blank_distant R
  obtain ⟨U,hU⟩ := c.first_reversed hf (T+J)
  obtain ⟨V,hV⟩ := c.late_halo (Caps.radius R p)
  obtain ⟨n,hn,hs⟩ := c.often (U+V)
  obtain ⟨i,hi,hin,hb⟩ := hU n (by omega) hs
  obtain ⟨L,rfl⟩ : ∃ L, i = T+L := ⟨i-T,by omega⟩
  let v := localState d p (back (run s n))
  have hv : run v n = w := by unfold v w;rw [localState_run,back_run]
  have hu : v.pos = u.pos := by simp only [u,v,localState,hb.pos]
  have hd : (back v).pos = (back u).pos := by
    have hd' : v.dir = u.dir := congrArg (rotateDir (inverseRotation d)) hb.dir
    simp only [back,hu,hd']
  have ht : -(R : Int) ≤ v.pos.1-T := by
    rw [hu]
    have := hD u.pos (by simp [zs])
    unfold R;omega
  have hlight : Light v n R := by
    constructor
    · rw [hv];exact hR _ (by simp [zs])
    · rw [hd];exact hR _ (by simp [zs])
    · rw [hv];exact fun z hz => hR _ (by simp [zs,hx _ hz])
    · obtain ⟨ys,_,hy⟩ := local_few d p (s := back (run s n)) (c.small n hs)
      exact ⟨ys,hy⟩
    · exact sparse_of_cluster hs (by omega) hm
  obtain ⟨hp',hb'⟩ := h.contact hb
  have hspread := spread_of_halo hc (hV n (by omega) hs)
  exact hlight.blocked (by rw [hu];exact hR _ (by simp [zs]))
    (by rw [hv];exact hR _ (by simp [zs])) hspread hr ht hp' (by omega)
    (hJ (12080+L) (by omega) J (Nat.le_refl _)).1 hb'

theorem Cluster.standard_thirteen {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : EventuallyStandard (back c.core)) :
    c.marks.length+13 ≤ k := by
  obtain ⟨T,_,_,ht⟩ := he
  obtain ⟨d,p,h⟩ := standard_chart ht.2
  exact c.aligned_thirteen hf (T := T) (d := d) (p := p) h

theorem Cluster.thirteen_obstruction {s : State} (c : Cluster s 13) (hf : FiniteSupport s.board) :
    ∃ q, c.marks = [q] ∧ ¬ EventuallyStandard (back c.core) := by
  obtain ⟨q,hq⟩ := c.thirteen_singleton hf
  refine ⟨q,hq,fun h => ?_⟩
  have := c.standard_thirteen hf h
  rw [hq,List.length_cons,List.length_nil] at this
  omega

theorem eventual_fourteen_of_single (s : State)
    (h : ∀ p d q, EventuallyStandard (one p d q)) : Floor s 14 := by
  by_cases hf : FiniteSupport s.board
  · apply floor_of_no_cluster hf
    intro c
    obtain ⟨q,hq,hn⟩ := c.thirteen_obstruction hf
    have hh : c.core = one c.pos c.dir q := by simp [Cluster.core,one,hq]
    apply hn
    rw [hh]
    exact h (back c.core).pos (back c.core).dir q
  · exact ⟨0,fun n _ xs hx => Nat.lt_of_not_le fun hl =>
      hf (finite_of_few (n := n) (k := 13) ⟨xs,hl,hx⟩)⟩

end LangtonsAnt.LowBlack

