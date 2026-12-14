import OuterFlanks

/-!
## Clearing the southwest corner from an upper reservoir

The charge at the opposite end can lie low when the tip is lateral;
we only exclude lines below -R-86, leaving room for this slack.
The southwest contact is more than 2400 units away on both axes.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner BoardTrace WideNotch

private theorem bound {R : Nat} {p : Point} (h : Small R p) (b : Bool) :
    (coord b p).natAbs ≤ R := by
  cases b
  · exact h.1
  · exact h.2

theorem room {v : State} {R d m : Nat} (h : WideNotch.Thin R v) (b : Bool)
    (fee : Charge d m)
    {p : Point} (hp : coord b p ≤ -(R : Int)-d-87) (hb : v.board p = true)
    (hq : Reservoir R v b)
    {zs : List Point} (hd : zs.Nodup)
    (hd' : ∀ r ∈ zs, coord b p+d < coord b r ∧ coord b r < -(R : Int)-86 ∧ v.board r = true) :
    m+8+zs.length ≤ 17 := by
  let B := (-coord b p-d-1).toNat
  obtain ⟨u,hu⟩ : ∃ u, ∀ z, (rotatePoint u z).1 = -coord b z := by
    cases b
    · exact ⟨.south,fun _ => rfl⟩
    · exact ⟨.west,fun _ => rfl⟩
  obtain ⟨xs,hx,lx,mx⟩ := h.band fee u B (by unfold B;omega) p (by rw [hu];unfold B;omega) hb
  obtain ⟨ys,hy,ly,my⟩ := hq
  have hx' (z : Point) (hz : z ∈ xs) : coord b z ≤ coord b p+d := by
    have hh := (mx z hz).1
    rw [hu] at hh
    unfold B at hh;omega
  have hy' (z : Point) (hz : z ∈ ys) : -(R : Int)-86 ≤ coord b z := (my z hz).2.1
  have hxy : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz t ht he => ?_⟩
    subst t
    have := hx' z hz
    have := hy' z ht
    omega
  have hu' : (zs++(xs++ys)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,hxy,fun z hz t ht he => ?_⟩
    subst t
    obtain ⟨h₀,h₁,_⟩ := hd' _ hz
    rcases List.mem_append.mp ht with hh | hh
    · have := hx' _ hh;omega
    · have := hy' _ hh;omega
  have hh := h.sparse _ hu' (by
    intro z hz
    rcases List.mem_append.mp hz with hw | hw
    · obtain ⟨_,h₁,h₂⟩ := hd' _ hw
      exact ⟨fun hj => by have := bound hj b;omega,h₂⟩
    rcases List.mem_append.mp hw with hl | hl
    · have := hx' _ hl
      exact ⟨fun hj => by have := bound hj b;omega,(mx _ hl).2⟩
    · exact ⟨(my _ hl).1,(my _ hl).2.2⟩)
  simp only [List.length_append] at hh
  omega

theorem bounded {v : State} {R : Nat} (h : WideNotch.Thin R v) (b : Bool)
    {p r : Point} (hp : coord b p ≤ -(R : Int)-100) (hb : v.board p = true)
    (hq : Reservoir R v b)
    (hr : coord b r < -(R : Int)-86) (hd : v.board r = true) :
    coord b r ≤ coord b p+6 := by
  apply Int.le_of_not_gt
  intro ht
  obtain ⟨a,ha,he,hf⟩ := h.partner b r (by omega) hd
  have hh := room h b eight_charge (p := p) (by omega) hb hq (zs := [a,r])
    (by simp [ha]) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by omega,by omega,hf⟩
      · exact ⟨by omega,hr,hd⟩)
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem unique {v : State} {R : Nat} (h : WideNotch.Thin R v) (b : Bool)
    {p r t : Point} (hp : coord b p ≤ -(R : Int)-100) (hb : v.board p = true)
    (hq : Reservoir R v b)
    (hr : coord b p+2 < coord b r) (hr' : coord b r < -(R : Int)-86) (hd : v.board r = true)
    (ht : coord b p+2 < coord b t) (ht' : coord b t < -(R : Int)-86) (hf : v.board t = true) :
    coord b r = coord b t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,he,ha'⟩ := h.partner b r (by omega) hd
  obtain ⟨u,hu,hg,hu'⟩ := h.partner b t (by omega) hf
  have h₀ : a ≠ u := fun h => hn (by rw [← he,← hg,h])
  have h₁ : a ≠ t := fun h => hn (by rw [← he,h])
  have h₂ : r ≠ u := fun h => hn (by rw [← hg,h])
  have h₃ : r ≠ t := fun h => hn (by rw [h])
  have hh := room h b six_charge (p := p) (by omega) hb hq (zs := [a,r,u,t])
    (by simp [ha,hu,h₀,h₁,h₂,h₃]) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨by omega,by omega,ha'⟩
      · exact ⟨by omega,hr',hd⟩
      · exact ⟨by omega,by omega,hu'⟩
      · exact ⟨by omega,ht',hf⟩)
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem strip {v : State} {R : Nat} (h : WideNotch.Thin R v) (b : Bool)
    {p : Point} (hp : coord b p ≤ -(R : Int)-100) (hb : v.board p = true)
    (hq : Reservoir R v b) :
    ∃ g, ∀ r, coord b r < -(R : Int)-86 → v.board r = true →
      Band (coord b p) g (coord b r) := by
  by_cases ha : ∃ t, coord b p+2 < coord b t ∧ coord b t < -(R : Int)-86 ∧ v.board t = true
  · obtain ⟨t,ht,ht',hf⟩ := ha
    refine ⟨coord b t,fun r hr hd => ?_⟩
    by_cases hr' : coord b p+2 < coord b r
    · exact .inr ⟨bounded h b hp hb hq hr hd,unique h b hp hb hq hr' hr hd ht ht' hf⟩
    · exact .inl (by omega)
  · exact ⟨0,fun r hr hd => .inl (Int.le_of_not_gt fun hr' => ha ⟨r,hr',hr,hd⟩)⟩

private theorem first_line {v : State} (h : FiniteSupport v.board)
    {p : Point} (hp : v.board p = true) (b : Bool) :
    ∃ q, v.board q = true ∧ ∀ r, v.board r = true → coord b q ≤ coord b r := by
  obtain ⟨xs,hx⟩ := h
  let ys := (xs.filter v.board).map (coord b)
  have hm (r : Point) (hr : v.board r = true) : coord b r ∈ ys :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hx _ hr,hr⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.min_mem (List.ne_nil_of_mem (hm p hp)))
  refine ⟨q,(List.mem_filter.mp hq).2,fun r hr => ?_⟩
  rw [he]
  exact List.min_le_of_mem (hm _ hr)

theorem patch {v : State} {R : Nat} (h : WideNotch.Thin R v) {p : Point}
    (hp : p.1 ≤ -(R : Int)-2400 ∧ p.2 ≤ -(R : Int)-2400) (hb : v.board p = true)
    (hpos : ∀ b, Reservoir R v b) :
    ∃ z g, (∀ r, v.board r = true → NorthEast z r) ∧ Near z p ∧ Clear z g v := by
  obtain ⟨a,ha,hx⟩ := first_line h.finite hb false
  obtain ⟨d,hd,hy⟩ := first_line h.finite hb true
  change ∀ r, v.board r = true → a.1 ≤ r.1 at hx
  change ∀ r, v.board r = true → d.2 ≤ r.2 at hy
  have h₁ := hx p hb
  have h₂ := hy p hb
  obtain ⟨x,hx'⟩ := strip h false (p := a) (show a.1 ≤ _ by omega) ha (hpos false)
  obtain ⟨y,hy'⟩ := strip h true (p := d) (show d.2 ≤ _ by omega) hd (hpos true)
  change ∀ r, r.1 < _ → v.board r = true → Band a.1 x r.1 at hx'
  change ∀ r, r.2 < _ → v.board r = true → Band d.2 y r.2 at hy'
  have ha' := hx' p (by omega) hb
  have hd' := hy' p (by omega) hb
  refine ⟨(a.1,d.2),(x,y),fun r hr => ⟨hx r hr,hy r hr⟩,?_,?_⟩
  · simp only [Band,Near] at ha' hd' ⊢;omega
  · intro r hr ht hs
    exact ⟨hx' r (by dsimp at hr;omega) hs,hy' r (by dsimp at ht;omega) hs⟩

theorem impossible (hv : Accepted) (hc : Complete) {v : State} {a : Point}
    {m R n : Nat} (h : Shell v a m R n) (hl : m ≤ 17) : False := by
  have ht := h.thin hl
  have hs : Slab v n R := ⟨h.start,h.stop,h.fresh,h.finite,ht.sparse⟩
  exact h.blocked (patch ht h.far h.mark (hs.reservoir hv hc h.spread))

end LangtonsAnt.LowBlack.OuterCap
