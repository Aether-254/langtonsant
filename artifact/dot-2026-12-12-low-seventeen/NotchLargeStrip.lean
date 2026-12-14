import NotchLargeTails
import NotchLargeBarrier

/-!
## Geometry at the southwest corner

At cap seventeen, two opposite distant marks on an axis force all
negative exterior marks into at most four lines: the first three and
at most one of the next four.  Applying this independently to columns
and rows gives the product window needed by the local calculation.
-/
namespace LangtonsAnt.LowBlack.WideNotch
open BoardTrace VirginCorner

theorem Thin.bounded {v : State} {R : Nat} (h : Thin R v) (b : Bool)
    {p q r : Point} (hp : coord b p ≤ -(R : Int)-7) (hb : v.board p = true)
    (hq : (R : Int)+7 ≤ coord b q) (hc : v.board q = true)
    (hr : coord b r < -(R : Int)) (hd : v.board r = true) :
    coord b r ≤ coord b p+6 := by
  apply Int.le_of_not_gt
  intro ht
  obtain ⟨a,ha,he,hf⟩ := h.partner b r (by omega) hd
  have hh := h.room b eight_charge (p := p) (by omega) hb hq hc (zs := [a,r])
    (by simp [ha]) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by omega,by omega,hf⟩
      · exact ⟨by omega,hr,hd⟩)
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem Thin.unique {v : State} {R : Nat} (h : Thin R v) (b : Bool)
    {p q r t : Point} (hp : coord b p ≤ -(R : Int)-7) (hb : v.board p = true)
    (hq : (R : Int)+7 ≤ coord b q) (hc : v.board q = true)
    (hr : coord b p+2 < coord b r) (hr' : coord b r < -(R : Int)) (hd : v.board r = true)
    (ht : coord b p+2 < coord b t) (ht' : coord b t < -(R : Int)) (hf : v.board t = true) :
    coord b r = coord b t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,he,ha'⟩ := h.partner b r (by omega) hd
  obtain ⟨u,hu,hg,hu'⟩ := h.partner b t (by omega) hf
  have h₀ : a ≠ u := fun h => hn (by rw [← he,← hg,h])
  have h₁ : a ≠ t := fun h => hn (by rw [← he,h])
  have h₂ : r ≠ u := fun h => hn (by rw [← hg,h])
  have h₃ : r ≠ t := fun h => hn (by rw [h])
  have hh := h.room b six_charge (p := p) (by omega) hb hq hc (zs := [a,r,u,t])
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

theorem Thin.strip {v : State} {R : Nat} (h : Thin R v) (b : Bool)
    {p q : Point} (hp : coord b p ≤ -(R : Int)-7) (hb : v.board p = true)
    (hq : (R : Int)+7 ≤ coord b q) (hc : v.board q = true) :
    ∃ g, ∀ r, coord b r < -(R : Int) → v.board r = true →
      Band (coord b p) g (coord b r) := by
  by_cases ha : ∃ t, coord b p+2 < coord b t ∧ coord b t < -(R : Int) ∧ v.board t = true
  · obtain ⟨t,ht,ht',hf⟩ := ha
    refine ⟨coord b t,fun r hr hd => ?_⟩
    by_cases hr' : coord b p+2 < coord b r
    · exact .inr ⟨h.bounded b hp hb hq hc hr hd,h.unique b hp hb hq hc hr' hr hd ht ht' hf⟩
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

def Axes (R : Nat) (v : State) : Prop :=
  ∀ b, ∃ q, (R : Int)+7 ≤ coord b q ∧ v.board q = true

theorem Thin.patch_axes {v : State} {R : Nat} (h : Thin R v) {p : Point}
    (hp : p.1 ≤ -(R : Int)-2400 ∧ p.2 ≤ -(R : Int)-2400) (hb : v.board p = true)
    (hpos : Axes R v) :
    ∃ z g, (∀ r, v.board r = true → NorthEast z r) ∧ Near z p ∧ Clear z g v := by
  obtain ⟨a,ha,hx⟩ := first_line h.finite hb false
  obtain ⟨d,hd,hy⟩ := first_line h.finite hb true
  change ∀ r, v.board r = true → a.1 ≤ r.1 at hx
  change ∀ r, v.board r = true → d.2 ≤ r.2 at hy
  have h₁ := hx p hb
  have h₂ := hy p hb
  obtain ⟨q,hq,hc⟩ := hpos false
  obtain ⟨r,hr,hs⟩ := hpos true
  obtain ⟨x,hx'⟩ := h.strip false (p := a) (show a.1 ≤ _ by omega) ha hq hc
  obtain ⟨y,hy'⟩ := h.strip true (p := d) (show d.2 ≤ _ by omega) hd hr hs
  change ∀ r, r.1 < _ → v.board r = true → Band a.1 x r.1 at hx'
  change ∀ r, r.2 < _ → v.board r = true → Band d.2 y r.2 at hy'
  have ha' := hx' p (by omega) hb
  have hd' := hy' p (by omega) hb
  refine ⟨(a.1,d.2),(x,y),fun r hr => ⟨hx r hr,hy r hr⟩,?_,?_⟩
  · simp only [Band,Near] at ha' hd' ⊢;omega
  · intro r hr ht hs
    exact ⟨hx' r (by dsimp at hr;omega) hs,hy' r (by dsimp at ht;omega) hs⟩

theorem Thin.patch {v : State} {R : Nat} (h : Thin R v) {p q : Point}
    (hp : p.1 ≤ -(R : Int)-2400 ∧ p.2 ≤ -(R : Int)-2400) (hb : v.board p = true)
    (hq : (R : Int)+7 ≤ q.1 ∧ (R : Int)+7 ≤ q.2) (hc : v.board q = true) :
    ∃ z g, (∀ r, v.board r = true → NorthEast z r) ∧ Near z p ∧ Clear z g v := by
  apply h.patch_axes hp hb
  intro b
  cases b
  · exact ⟨q,hq.1,hc⟩
  · exact ⟨q,hq.2,hc⟩

theorem Thin.blocked {v : State} {R n i : Nat} (h : Thin R v) (hc₀ : Certified)
    (hc : BlackContact blank v i) (hi : 12080 ≤ i) (hin : i ≤ n)
    (hp : (run blank i).pos.1 ≤ -(R : Int)-2400 ∧ (run blank i).pos.2 ≤ -(R : Int)-2400)
    {q : Point} (hq : (R : Int)+7 ≤ q.1 ∧ (R : Int)+7 ≤ q.2) (hb : v.board q = true)
    (he : Small R (run v n).pos) (hf : ∀ p, (run v n).board p = true → Small R p) : False := by
  obtain ⟨z,g,hs,hm,hv⟩ := h.patch ⟨by omega,by omega⟩ hc.black hq hb
  have hz := hs _ hc.black
  have ha : ∀ p, Small R p → NorthEast z p := by
    simp only [Small,NorthEast] at hz ⊢
    intro p h;omega
  apply obstruction hc₀ hc hi hin (by unfold NorthEast at hz;omega) hm hv _ (by
    unfold NorthEast at hz;unfold Small at he;omega)
  intro j hj
  obtain ⟨a,_,hx,hy,ht⟩ := TraceHull.orthant v n j hj .south
  have hh : NorthEast z (run v a).pos := by
    rcases ht with ht | ht | ht
    · rw [ht,hc.pos]
      exact ha (0,0) (by simp [Small])
    · rw [ht];exact ha _ he
    · by_cases hm : v.board (run v a).pos = true
      · exact hs _ hm
      · apply ha
        apply hf
        cases hu : (run v n).board (run v a).pos <;> cases hw : v.board (run v a).pos <;>
          simp [hu,hw] at ht hm ⊢
  simp only [rotatePoint,NorthEast] at hx hy hh ⊢
  omega

end LangtonsAnt.LowBlack.WideNotch
