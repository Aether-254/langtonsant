import LightPotential

/-!
# Soundness of the two-strand reduction

The case of a completely white seam deserves a separate check. Three
consecutive white crossings would revisit the same central lane. But
in an all-white row every visit has stable rank zero, hence each lane
can occur only once.
-/
namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem same_of_lane {v p q : Point} (hz : layer v = 0)
    (he : layer p = layer q) (hd : v.1 ∣ q.1 - p.1) : Drift.SameClass v p q := by
  obtain ⟨z,h⟩ := hd
  have hv : v.2 = -v.1 := by unfold layer weight at hz;omega
  unfold layer weight at he
  refine ⟨z,?_⟩
  apply Prod.ext <;> simp only [addPoint,scalePoint,hv,Int.neg_mul,Int.mul_comm z] <;> omega

private theorem all_zero (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : ∀ i, i < P → atRow r i = t → r i = false)
    {i : Nat} (hi : i < P) (ht : atRow r i = t) :
    Drift.stableRank P r i = 0 := by
  by_cases he : Drift.stableRank P r i = 0
  · exact he
  have hm : i ∈ Drift.classPhases (wordDrift P r) P r (wordPos r i) :=
    Drift.mem_classPhases.mpr ⟨hi,Drift.SameClass.refl _ _⟩
  have hb := Drift.stableRank_lt_class_length rfl h.2.1 hm
  obtain ⟨j,hj,hr⟩ := Drift.stableRank_surjective_on_class (r:=1)
    (c:=wordPos r i) rfl h.2.1 (by omega)
  obtain ⟨jp,jc⟩ := Drift.mem_classPhases.mp hj
  have hc := hw j jp ((layer_eq_of_sameClass hz jc).trans ht)
  rw [Drift.consistentWord_stableRank_color h jp,hr] at hc
  contradiction

namespace Band
open Node
variable (A : Band P r t) {x y z w : Node} {l r' : List Node}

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
  have hm : Drift.SameClass (wordDrift P r) (wordPos r (A.middle x)) (wordPos r (A.middle z)) := by
    apply same_of_lane A.zero (hx.trans hz.symm)
    rw [show (wordPos r (A.middle z)).1 - (wordPos r (A.middle x)).1 =
       (wordPos r (A.phase y)).1 - (wordPos r (A.phase x)).1 - dx y +
      ((wordPos r (A.phase z)).1 - (wordPos r (A.phase y)).1 - dx z) +
      ((wordPos r (A.middle z)).1 - (wordPos r (A.phase z)).1) -
      ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hs
  have h₁ := all_zero A.word A.zero (A.fresh g h) (A.middle_lt x) hx
  have h₂ := all_zero A.word A.zero (A.fresh g h) (A.middle_lt z) hz
  have he : A.middle x = A.middle z :=
    Drift.stableRank_injective_on_class (c:=wordPos r (A.middle z)) rfl A.word.2.1
      (Drift.mem_classPhases.mpr ⟨A.middle_lt x,hm⟩)
      (Drift.mem_classPhases.mpr ⟨A.middle_lt z,Drift.SameClass.refl _ _⟩)
      (h₁.trans h₂.symm)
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

end Band

/-- Three consecutive strictly interior odd rows cannot all have
    the minimal four visits. -/
theorem triple (hs : scan [] 4 = true) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    (hl : botLayer P r < t) (hu : t+4 < topLayer P r) (ho : t%2=1) :
    13 ≤ (layerPhases P r t).length + (layerPhases P r (t+2)).length +
      (layerPhases P r (t+4)).length := by
  have ha := four h hz hl (by omega) ho
  have hb := four h hz (t:=t+2) (by omega) (by omega) (by omega)
  have hc := four h hz (t:=t+4) (by omega) hu (by omega)
  apply Classical.byContradiction
  intro no
  obtain ⟨lo⟩ := extract h hz hl (by omega) ho (by omega)
  obtain ⟨mid⟩ := extract h hz (t:=t+2) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hi⟩ := extract h hz (t:=t+2+2) (by omega) (by omega) (by omega)
    (by rw [show t+2+2=t+4 by omega];omega)
  let A : Band P r t := ⟨h,hz,ho,lo,mid⟩
  let B : Band P r (t+2) := ⟨h,hz,by omega,mid,hi⟩
  cases e : beta r mid.wu with
  | false => exact A.no_return hs hk (x:=.d) (by decide) e
  | true => exact B.no_return hs hk (x:=.a) (by decide) e

end LangtonsAnt.OddTransit.Light
