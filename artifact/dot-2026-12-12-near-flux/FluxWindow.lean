import FluxPlacement

/-!
# One distinct exterior or initially black query per clean oblique crossing
-/

namespace LangtonsAnt.NearAxis.Flux

/-- The white premise concerns only the D launch columns. -/
def Window (H D : Int) : Prop :=
  ∀ {X B : Int} {s : State} {n : Nat}, s.pos.1<X →
    (∀ p : Point, X≤p.1 → p.1<X+D → s.board p=false) →
    (X+B+H+1)%2=axisParity s →
    (∀ t, t<n → X≤(run s t).pos.1 → (run s t).pos.1<X+D →
      B≤(run s t).pos.2 ∧ (run s t).pos.2<B+H) →
    (run s n).pos.1<X+D

theorem eight : Window 8 7 := by
  intro X B s n hs hw hp hi
  apply AxialWindow.prefix_barrier (B:=B) AxialWindow.Eight.safe hs
    (fun p h => hw p h.1 h.2.1) (by omega)
  intro t ht hl hr
  have := hi t ht hl hr
  omega

theorem nine : Window 9 11 := by
  intro X B s n hs hw hp hi
  apply AxialNine.prefix_barrier (B:=B) AxialNine.Generated.safe hs
    (fun p h => hw p h.1 h.2.1) (by omega)
  intro t ht hl hr
  have := hi t ht hl hr
  omega

theorem ten : Window 10 20 := by
  intro X B s n hs hw hp hi
  exact AxialTen.Certified.aligned (B:=B) hs (fun p h h' _ _ => hw p h h') (by omega) hi

variable {H D X B : Int} {s : State} {n : Nat}

private theorem east (h : Window H D) (h₀ : s.pos.1<X) (h₁ : X+D≤(run s n).pos.1)
    (hp : (X+B+H+1)%2=axisParity s) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+D ∧
      ((run s i).pos.2<B ∨ B+H≤(run s i).pos.2 ∨ s.board (run s i).pos=true) := by
  apply Classical.byContradiction
  intro hn
  let t : State := {s with board := fun p =>
    if X≤p.1 ∧ p.1<X+D then false else s.board p}
  have he : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
    apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
    intro i hi
    change _ = if X≤(run s i).pos.1 ∧ (run s i).pos.1<X+D then false else _
    split
    · rename_i hh
      cases hb : s.board (run s i).pos with
      | false => rfl
      | true => exact False.elim (hn ⟨i,hi,hh.1,hh.2,Or.inr (Or.inr hb)⟩)
    · rfl
  have hu : X+D≤(run t n).pos.1 := by rw [←he n (by omega)]; exact h₁
  apply Int.not_lt_of_ge hu
  apply h (s:=t) (B:=B) h₀ (by intro p hx hy; exact ite_eq_left ⟨hx,hy⟩) hp
  intro i hi hl hr
  rw [←he i (by omega)] at hl hr ⊢
  have hbad : ¬ ((run s i).pos.2<B ∨ B+H≤(run s i).pos.2) := by
    rintro (hy | hy)
    · exact hn ⟨i,hi,hl,hr,Or.inl hy⟩
    · exact hn ⟨i,hi,hl,hr,Or.inr (Or.inl hy)⟩
  omega

def Paid (a b L U : Int) (s : State) (q : Point) : Prop :=
  level a b q<L ∨ U<level a b q ∨ s.board q=true

variable {a b L U z : Int}

theorem raw_crossing (h : Window H D) (ha : 0<a) (hb : 0≤b) (rev : Bool)
    (hw : U-L<cost a b H D)
    (h₀ : z<s.pos.2) (h₁ : (run s n).pos.2<z-(D+pitch a b-1)) :
    ∃ i, i<n ∧ z-(D+pitch a b-1)<(run s i).pos.2 ∧ (run s i).pos.2≤z ∧
      (a*across rev (run s i).pos.1 + b*(run s i).pos.2 < L ∨
       U<a*across rev (run s i).pos.1 + b*(run s i).pos.2 ∨ s.board (run s i).pos=true) := by
  let p := axisParity (rotateState .west s)
  obtain ⟨u,Y,hy,hy',hal,hl,hu⟩ := bounded_placement ha hb L z (residual rev H p)
  have hp : 0≤p ∧ p<2 := by unfold p axisParity;omega
  have he : -Y+D≤(run (rotateState .west s) n).pos.1 := by
    rw [rotate_run]
    change -Y+D≤ -(run s n).pos.2
    omega
  have hs : (rotateState .west s).pos.1 < -Y := by
    change -s.pos.2 < -Y
    omega
  have ht := east h hs he (alignment hp hal)
  simp only [rotate_run] at ht
  simp [rotateState,rotatePoint,inverseRotation] at ht
  obtain ⟨i,hi,hyl,hyh,hbad⟩ := ht
  refine ⟨i,hi,by omega,by omega,?_⟩
  by_cases hq : s.board (run s i).pos=true
  · exact Or.inr (Or.inr hq)
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_⟩ := slab_geometry (rev:=rev) (x:=(run s i).pos.1) (y:=(run s i).pos.2)
    ha hb hl hu hw (by omega) (by omega) (by omega) (by omega)
  rcases hbad with hbad|hbad|hbad
  · omega
  · omega
  · exact hq hbad

theorem south_crossing (h : Window H D) (ha : 0<a) (hw : U-L<cost a b.natAbs H D)
    (h₀ : z<s.pos.2) (h₁ : (run s n).pos.2<z-(D+pitch a b.natAbs-1)) :
    ∃ i, i<n ∧ z-(D+pitch a b.natAbs-1)<(run s i).pos.2 ∧ (run s i).pos.2≤z ∧
      Paid a b L U s (run s i).pos := by
  by_cases hb : 0≤b
  · rw [←Int.eq_natAbs_of_nonneg hb] at hw h₁ ⊢
    exact raw_crossing h ha hb false hw h₀ h₁
  have he : (b.natAbs:Int) = -b := by omega
  rw [he] at hw h₁ ⊢
  rw [show U-L= -L-(-U) by omega] at hw
  obtain ⟨i,hi,hx,hy,hh⟩ := raw_crossing h ha (by omega) true hw h₀ h₁
  simp only [across,↓reduceIte,Int.mul_neg,Int.neg_mul] at hh
  refine ⟨i,hi,hx,hy,?_⟩
  unfold Paid level
  rcases hh with hh|hh|hh
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr hh)

end LangtonsAnt.NearAxis.Flux
