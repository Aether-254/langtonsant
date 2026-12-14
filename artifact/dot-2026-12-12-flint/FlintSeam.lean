import FlintOrder

/-!
# From one-sided seams to the existing two-strand checker

Only the incidence hypothesis has changed. The ordered paths, meter,
and the closed four-slot search are the previous ones. We also record
the separation of the two through lanes on a closed seam.
-/
namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int}

namespace Seam
open Node
variable (A : Seam P r t) {x y : Node}

def meter (hk : 2 ≤ (wordDrift P r).1) : Meter where
  k := (wordDrift P r).1
  P := P
  lanes := hk
  pos := by have := A.word.period_pos;omega
  x n := (wordPos r (A.phase n)).1
  score n := score P r (A.phase n)

theorem from_white (hk : 2 ≤ (wordDrift P r).1) (hx : x ∈ whites) :
    (A.meter hk).before x (mate x) :=
  ⟨lane_prior (A.white_pre hx),score_prior A.word hk (A.lt _) (A.lt _) (A.white_pre hx)⟩

theorem gap_score (x : Node) :
    score P r (A.middle x) = score P r (A.phase x) + (wordDrift P r).1 := by
  unfold middle
  rw [score_step (A.lt x)]
  rcases A.out_axis x with h|h <;> simp [h,stepX]

theorem gap_lane (x : Node) :
    (wordDrift P r).1 ∣ (wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1 := by
  have he := lane_step (A.lt x) r
  rcases A.out_axis x with h|h <;> simpa [h,stepX,middle] using he

theorem gap_in (h : A.link x y) :
    inDir r (A.middle x) = if high x then .south else .north :=
  (inDir_nextPhase A.word.1 (A.lt x)).trans (A.source_dir h.1)

theorem gap_out (h : A.link x y) :
    outDir r (A.middle x) = if high y then .east else .west := by
  rw [← inDir_nextPhase A.word.1 (A.middle_lt x), h.2,A.target_dir (A.reaches h)]

theorem color (h : A.link x y) : lit (x,y) = !(r (A.middle x)) := by
  have he := A.gap_out h
  unfold outDir at he
  rw [A.gap_in h] at he
  cases h₁ : high x <;> cases h₂ : high y <;> cases h₃ : r (A.middle x) <;>
    simp [lit,h₁,h₂,h₃,turn,Direction.right,Direction.left] at he ⊢

theorem projection (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) :
    (A.meter hk).step x y := by
  have hx : stepX (outDir r (A.middle x)) = dx y := by
    rw [A.gap_out h]
    cases hh : high y <;> simp [dx,hh,stepX]
  have h₁ := score_step (A.middle_lt x) r
  have h₂ := lane_step (A.middle_lt x) r
  rw [h.2,hx,A.gap_score] at h₁
  rw [h.2,hx] at h₂
  simp only [Meter.step,meter]
  constructor
  · have hd := Int.dvd_add h₂ (A.gap_lane x)
    rw [show (wordPos r (A.phase y)).1 - (wordPos r (A.phase x)).1 - dx y =
      (wordPos r (A.phase y)).1 - (wordPos r (A.middle x)).1 - dx y +
        ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hd
  · omega

theorem echo (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) (hc : lit (x,y) = false) :
    ∃ z w, A.link z w ∧ lit (z,w) = true ∧ (A.meter hk).before z x := by
  have hr : r (A.middle x) = true := by rw [A.color h] at hc;simpa using hc
  have hm : A.middle x ∈ layerPhases P r (t+1) :=
    mem_layerPhases.mpr ⟨A.middle_lt x,(A.into x).mp h.1⟩
  obtain ⟨u,hu,cu,pu⟩ := white_predecessor A.word A.zero hm hr
  obtain ⟨ hup,hue⟩ := mem_layerPhases.mp hu
  obtain ⟨z,w,hl,hz⟩ := A.central hup hue
  subst u
  refine ⟨z,w,hl,by rw [A.color hl,cu];rfl,?_⟩
  have ht := score_prior A.word hk (A.middle_lt x) (A.middle_lt z) pu
  rw [A.gap_score,A.gap_score] at ht
  simp only [Meter.before,meter]
  constructor
  · have hd := Int.dvd_sub (Int.dvd_add (lane_prior pu) (A.gap_lane z)) (A.gap_lane x)
    rw [show (wordPos r (A.phase x)).1 - (wordPos r (A.phase z)).1 =
      (wordPos r (A.middle x)).1 - (wordPos r (A.middle z)).1 +
        ((wordPos r (A.middle z)).1 - (wordPos r (A.phase z)).1) -
        ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hd
  · omega

variable {z w : Node} {l r' : List Node}

theorem fresh (g : A.flow.Draw l r') (h : ∀ e ∈ edges l r', lit e = true)
    (i : Nat) (hi : i < P) (ht : atRow r i = t+1) : r i = false := by
  obtain ⟨x,y,hxy,hx⟩ := A.central hi ht
  have he := h (x,y) (g.complete hxy)
  rw [A.color hxy,hx] at he
  simpa using he

theorem no_three (hk : 2 ≤ (wordDrift P r).1) (g : A.flow.Draw l r')
    (h : ∀ e ∈ edges l r', lit e = true)
    (p : A.link x y) (q : A.link y z) (u : A.link z w) : False := by
  have hx : atRow r (A.middle x) = t+1 := (A.into x).mp p.1
  have hz : atRow r (A.middle z) = t+1 := (A.into z).mp u.1
  have hd : dx y + dx z = 0 := by
    have he := h (y,z) (g.complete q)
    cases hy : high y <;> cases hz : high z <;> simp [lit,dx,hy,hz] at he ⊢ <;> omega
  have p₁ := (A.projection hk p).1
  have p₂ := (A.projection hk q).1
  simp only [meter] at p₁ p₂
  have hs := Int.dvd_sub (Int.dvd_add (Int.dvd_add p₁ p₂) (A.gap_lane z)) (A.gap_lane x)
  have hl : lane P r (A.middle z) = lane P r (A.middle x) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [show (wordPos r (A.middle z)).1 - (wordPos r (A.middle x)).1 =
       (wordPos r (A.phase y)).1 - (wordPos r (A.phase x)).1 - dx y +
      ((wordPos r (A.phase z)).1 - (wordPos r (A.phase y)).1 - dx z) +
      ((wordPos r (A.middle z)).1 - (wordPos r (A.phase z)).1) -
      ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hs
  have he : A.middle x = A.middle z := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,ei,_,ci⟩ := black_in_class A.word A.zero (A.middle_lt x) (A.middle_lt z)
      (hx.trans hz.symm) hl.symm hn
    rw [A.fresh g h _ hi (ei.trans hx)] at ci;contradiction
  have hn := congrArg (prevPhase P) he
  unfold middle at hn
  rw [prevPhase_nextPhase (A.lt x),prevPhase_nextPhase (A.lt z)] at hn
  have := A.inject hn
  have := A.grows p
  have := A.grows q
  subst z
  omega

theorem short (hk : 2 ≤ (wordDrift P r).1) (g : A.flow.Draw l r')
    (h : ∀ e ∈ edges l r', lit e = true)
    {s t : Node} {xs : List Node} (p : A.flow.Route s xs t) : xs.length ≤ 1 := by
  cases p with
  | done _ => simp
  | pass h₁ _ p =>
    cases p with
    | done _ => simp
    | pass h₂ _ p =>
      cases p with
      | done h₃ => exact (A.no_three hk g h h₁ h₂ h₃).elim
      | pass h₃ _ _ => exact (A.no_three hk g h h₁ h₂ h₃).elim

theorem accept (hk : 2 ≤ (wordDrift P r).1) (g : A.flow.Draw l r') :
    admit l r' = true := by
  apply (A.meter hk).accept g.white
  · intro e he
    exact A.projection hk (g.sound he)
  · intro x hx
    exact A.from_white hk (g.white hx)
  · rintro ⟨x,y⟩ he hc
    obtain ⟨z,w,hw,cl,pr⟩ := A.echo hk (g.sound he) hc
    exact ⟨(z,w),g.complete hw,cl,pr⟩
  · intro hw
    exact ⟨A.short hk g hw g.up,A.short hk g hw g.down⟩

/-- Neither row admits a white return into this seam. -/
theorem no_return (hs : scan [] 4 = true) (hk : 2 ≤ (wordDrift P r).1)
    (hx : x ∈ whites) : ¬A.source x := by
  obtain ⟨l,r',g⟩ := A.flow.draw
  have hempty := empty_of_scan hs g.white g.nodup (A.accept hk g)
  intro h
  obtain ⟨y,hy⟩ := A.ahead h
  have hv := g.live hy
  rw [hempty] at hv
  simp at hv
  rcases hv with rfl|rfl <;> simp [whites] at hx

variable (hk : 2 ≤ (wordDrift P r).1)
include A hk

theorem two : A.flow.Draw [] [] := by
  obtain ⟨l,r',g⟩ := A.flow.draw
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (empty_of_scan checked g.white g.nodup (A.accept hk g))
  exact g

theorem center_white : ∀ i, i<P → atRow r i=t+1 → r i=false := by
  apply A.fresh (A.two hk)
  intro e he
  simp [edges,path,start,finish,arcs] at he
  rcases he with rfl | rfl <;> rfl

theorem distinct : lane P r (A.phase U) ≠ lane P r (A.phase D) := by
  intro he
  have h₁ : atRow r (A.middle U) = t+1 := (A.into U).mp (A.starts (.inl rfl))
  have h₂ : atRow r (A.middle D) = t+1 := (A.into D).mp (A.starts (.inr rfl))
  have hl : lane P r (A.middle U) = lane P r (A.middle D) :=
    (lane_vertical (A.lt U) (A.out_axis U)).trans
      (he.trans (lane_vertical (A.lt D) (A.out_axis D)).symm)
  have hn : A.middle U ≠ A.middle D := by
    intro hm
    have hh := congrArg (prevPhase P) hm
    unfold middle at hh
    rw [prevPhase_nextPhase (A.lt U),prevPhase_nextPhase (A.lt D)] at hh
    have := A.inject hh
    contradiction
  obtain ⟨k,hkP,he',_,hc⟩ :=
    black_in_class A.word A.zero (A.middle_lt U) (A.middle_lt D) (h₁.trans h₂.symm) hl hn
  rw [A.center_white hk k hkP (he'.trans h₁)] at hc
  contradiction

theorem offset : lane P r A.lo.up ≠ right P r (lane P r A.lo.down) := by
  have p : A.link D C := (A.two hk).sound (e:=(D,C)) (by simp [edges,path,start,finish,arcs])
  have ho : outDir r (A.middle D) = .west := A.gap_out p
  have he := lane_west (A.middle_lt D) ho
  rw [p.2] at he
  have hd : lane P r (A.middle D) = lane P r (A.phase D) :=
    lane_vertical (A.lt D) (A.out_axis D)
  exact fun hx => A.distinct hk (hx.trans (he.trans hd))

theorem offset_high : lane P r A.hi.up ≠ right P r (lane P r A.hi.down) := by
  have p : A.link U V := (A.two hk).sound (e:=(U,V)) (by simp [edges,path,start,finish,arcs])
  have ho : outDir r (A.middle U) = .east := A.gap_out p
  have he := lane_east (A.middle_lt U) ho
  rw [p.2] at he
  have hd : lane P r (A.middle U) = lane P r (A.phase U) :=
    lane_vertical (A.lt U) (A.out_axis U)
  rw [hd] at he
  exact fun hx => A.distinct hk (right_inject (he.trans hx))

end Seam
end LangtonsAnt.OddTransit.Light
