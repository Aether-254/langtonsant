import NotchLargeAhead

/-!
## A localized residue if the reverse comparison is standard

The exterior budget is arbitrary up to 17.  The missing-positive-axis
alternative is genuine: a distant closed quadrant need not supply
a single witness far in both coordinates.
-/

namespace LangtonsAnt.LowBlack.WideNotch
open VirginCorner Notch Caps

def Budget (m R : Nat) (v : State) : Prop :=
  ∀ xs : List Point, xs.Nodup → (∀ p ∈ xs, ¬ Small R p ∧ v.board p = true) → xs.length ≤ m

def Patched (v : State) (a : Point) : Prop :=
  ∃ z g, (∀ r, v.board r = true → NorthEast z r) ∧ Near z a ∧ Clear z g v

structure Shell (v : State) (a : Point) (m R n : Nat) : Prop where
  start : Small R (back (run v n)).pos
  stop : Small R (back v).pos
  fresh : ∀ p, (run v n).board p = true → Small R p
  finite : FiniteSupport v.board
  sparse : Budget m R v
  spread : Spread (R+80) v
  far : a.1 ≤ -(R : Int)-2400 ∧ a.2 ≤ -(R : Int)-2400
  mark : v.board a = true
  blocked : ¬ Patched v a

theorem Shell.thin {v : State} {a : Point} {m R n : Nat} (h : Shell v a m R n)
    (hl : m ≤ 17) : Thin R v :=
  thin_of_reverse h.start h.stop h.fresh h.finite
    (fun xs hd hx => Nat.le_trans (h.sparse xs hd hx) hl)

theorem Shell.missing {v : State} {a : Point} {m R n : Nat} (h : Shell v a m R n)
    (hl : m ≤ 17) : ¬ Axes R v :=
  fun hx => h.blocked ((h.thin hl).patch_axes h.far h.mark hx)

private theorem budget_of_selection {s : State} {k m R n : Nat} {c : Cluster s k} {d : Direction}
    {p : Point} (hn : c.sel n) (hk : k ≤ c.marks.length+m)
    (hm : ∀ z ∈ c.marks, Small R (localPoint d p z))
    (xs : List Point) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, ¬ Small R z ∧ (localState d p (back (run s n))).board z = true) :
    xs.length ≤ m := by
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

theorem residue (cert : Certified) {s : State} {k m T : Nat} {d : Direction} {p : Point}
    (c : Cluster s k) (hf : FiniteSupport s.board)
    (h : Aligned (back c.core) d p T) (hk : k ≤ c.marks.length+m) :
    ∃ v a R n, Shell v a m R n ∧ (Separate c.core (back c.core) → Axes R v) := by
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
  have hc : Small (R+80) (localPoint d p c.pos) := by
    have := hR (localPoint d p c.pos) (by simp [zs]);unfold Small at *;omega
  have hm (q : Point) (hq : q ∈ c.marks) : Small R (localPoint d p q) :=
    hR _ (by
      have hx : localPoint d p q ∈ c.marks.map (localPoint d p) := List.mem_map.mpr ⟨q,hq,rfl⟩
      simp only [zs,List.mem_cons,List.mem_append,hx,or_true])
  obtain ⟨J,_,hJ⟩ := blank_distant (R+2500)
  obtain ⟨U,hU⟩ := c.first_reversed hf (T+J)
  obtain ⟨V,hV⟩ := c.late_halo (Caps.radius (R+80) p)
  obtain ⟨I,hI⟩ : ∃ I, Separate c.core (back c.core) → ∀ i ≥ I,
      (R : Int)+7 ≤ (run (localState d p c.core) i).pos.1 ∧
      (R : Int)+7 ≤ (run (localState d p c.core) i).pos.2 := by
    by_cases he : Separate c.core (back c.core)
    · obtain ⟨I,hI⟩ := ahead h he (R+7)
      refine ⟨I,fun _ i hi => ?_⟩
      have hh := hI i hi
      simp only [along,show (0 : Int) < 2 by decide,ite_true] at hh
      omega
    · exact ⟨0,fun h => (he h).elim⟩
  obtain ⟨B,hB⟩ := c.blockers hf I
  obtain ⟨n,hn,hs⟩ := c.often (U+V+B)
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
  have hh : ∀ z, (run v n).board z = true → Small R z := by
    rw [hv];exact fun z hz => hR _ (by simp [zs,hx _ hz])
  obtain ⟨hp',hb'⟩ := h.contact hb
  let a := (run blank (12080+L)).pos
  have hfar : a.1 ≤ -(R : Int)-2400 ∧ a.2 ≤ -(R : Int)-2400 := by
    have := (hJ (12080+L) (by omega) J (Nat.le_refl _)).1
    unfold a;omega
  refine ⟨v,a,R,n,?_,?_⟩
  · constructor
    · rw [hv];exact hR _ (by simp [zs])
    · rw [hd];exact hR _ (by simp [zs])
    · exact hh
    · obtain ⟨ys,_,hy⟩ := local_few d p (s := back (run s n)) (c.small n hs)
      exact ⟨ys,hy⟩
    · exact budget_of_selection hs hk hm
    · exact spread_of_halo hc (hV n (by omega) hs)
    · exact hfar
    · exact hb'
    · exact blocked_of_patch cert hh (by rw [hu];exact hR _ (by simp [zs]))
        (by rw [hv];exact hR _ (by simp [zs])) hr ht hp' (by omega) hfar hb'
  · intro he b
    obtain ⟨j,hj,_,_,_,hq,_⟩ := hB n (by omega) hs
    have hx' := hI he j hj
    refine ⟨(run (localState d p c.core) j).pos,?_,?_⟩
    · cases b
      · exact hx'.1
      · exact hx'.2
    · rw [localState_run]
      exact (local_black d p (back (run s n)) (run c.core j).pos).trans hq

theorem separate (cert : Certified) {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : EventuallyStandard (back c.core))
    (hs : Separate c.core (back c.core)) : c.marks.length+18 ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  obtain ⟨T,_,_,ht⟩ := he
  obtain ⟨d,p,h⟩ := standard_chart ht.2
  obtain ⟨_,_,_,_,hh,hx⟩ := residue cert c hf (d := d) (p := p) (T := T) (m := 17) h (by omega)
  exact hh.missing (Nat.le_refl _) (hx hs)

end LangtonsAnt.LowBlack.WideNotch
