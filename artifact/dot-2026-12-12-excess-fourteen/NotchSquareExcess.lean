import NotchSquarePatch
import LowFourteen

/-!
# Fourteen-mark excess for clusters with a standard reversed core

The assumption here concerns the finite comparison formed by the
persistent marks and the reversed pose, not the original trajectory.
A cluster under a cap of fourteen can only have an empty, a singleton,
or a two-mark core. The nonempty cases have a nonstandard comparison.
-/
namespace LangtonsAnt.LowBlack
open VirginCorner Notch Caps

private theorem sparse_thirteen {s : State} {k R n : Nat} {c : Cluster s k} {d : Direction}
    {p : Point} (hn : c.sel n) (hk : k ≤ c.marks.length+13)
    (hm : ∀ z ∈ c.marks, Small R (localPoint d p z))
    (xs : List Point) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, ¬ Small R z ∧ (localState d p (back (run s n))).board z = true) :
    xs.length ≤ 13 := by
  have hu : (xs.map (place d p)).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map (place d p)
    intro a b hn he
    exact hn (by simpa only [localPoint_place] using congrArg (localPoint d p) he)
  have hh := Cluster.extra_size hn hu (by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    refine ⟨(hx _ ha).2,fun he => (hx _ ha).1 ?_⟩
    simpa only [localPoint_place] using hm _ he)
  rw [List.length_map] at hh;omega

theorem Cluster.aligned_fourteen {s : State} {k T : Nat} {d : Direction} {p : Point}
    (c : Cluster s k) (hf : FiniteSupport s.board)
    (h : Aligned (back c.core) d p T) : c.marks.length+14 ≤ k := by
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
  have hlight : Spare v n R := by
    constructor
    · rw [hv];exact hR _ (by simp [zs])
    · rw [hd];exact hR _ (by simp [zs])
    · rw [hv];exact fun z hz => hR _ (by simp [zs,hx _ hz])
    · obtain ⟨ys,_,hy⟩ := local_few d p (s := back (run s n)) (c.small n hs)
      exact ⟨ys,hy⟩
    · exact sparse_thirteen hs (by omega) hm
  obtain ⟨hp',hb'⟩ := h.contact hb
  have hspread := spread_of_halo hc (hV n (by omega) hs)
  exact hlight.blocked (by rw [hu];exact hR _ (by simp [zs]))
    (by rw [hv];exact hR _ (by simp [zs])) hspread hr ht hp' (by omega)
    (hJ (12080+L) (by omega) J (Nat.le_refl _)).1 hb'

theorem Cluster.standard_fourteen {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : EventuallyStandard (back c.core)) :
    c.marks.length+14 ≤ k := by
  obtain ⟨T,_,_,ht⟩ := he
  obtain ⟨d,p,h⟩ := standard_chart ht.2
  exact c.aligned_fourteen hf (T := T) (d := d) (p := p) h

theorem Cluster.fourteen_nonempty {s : State} (c : Cluster s 14)
    (hf : FiniteSupport s.board) (hn : c.marks ≠ []) :
    c.marks.length ≤ 2 ∧ ¬ EventuallyStandard (back c.core) := by
  have hl := c.excess_twelve
  refine ⟨by omega,fun he => ?_⟩
  have := c.standard_fourteen hf he
  exact hn (List.length_eq_zero_iff.mp (by omega))

theorem Cluster.fourteen_pair_of_single {s : State} (c : Cluster s 14)
    (hf : FiniteSupport s.board)
    (h : ∀ p d q, EventuallyStandard (one p d q)) :
    c.marks = [] ∨ ∃ a b, c.marks = [a,b] ∧ a ≠ b ∧
      ¬ EventuallyStandard (back c.core) := by
  by_cases he : c.marks = []
  · exact Or.inl he
  obtain ⟨hl,hns⟩ := c.fourteen_nonempty hf he
  right
  cases hm : c.marks with
  | nil => contradiction
  | cons a xs =>
    cases xs with
    | nil =>
      exfalso
      apply hns
      have hh : c.core = one c.pos c.dir a := by simp [Cluster.core,one,hm]
      rw [hh]
      exact h (back c.core).pos (back c.core).dir a
    | cons b ys =>
      rw [hm,List.length_cons,List.length_cons] at hl
      have hh : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst ys
      have := c.unique
      rw [hm] at this
      refine ⟨a,b,rfl,?_,hns⟩
      exact (List.nodup_cons.mp this).1 ∘ fun e => List.mem_singleton.mpr e

end LangtonsAnt.LowBlack
