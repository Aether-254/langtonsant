import BasinReedAxis

/-!
# Two transverse slope bounds force the certified strip

The intercept 13 is fixed by the already certified classifier.
It need not equal the axial width cap w. For a standard track,
the converse follows from its eventual width-ten diagonal strip.
-/
namespace LangtonsAnt.Basin.Reed
open Grid Cone

variable {s : State} {q : Bool} {A B : Int} {w : Nat}

theorem standard_angle (hs : EventuallyStandard s) (q : Bool) :
    ∃ A, Angle s q A := by
  obtain ⟨r,b,T,h⟩ := WidthTen.standard_captured_ten hs
  refine ⟨s.pos.1+T,?_⟩
  rintro x y z t hx ht ⟨i,hi⟩ ⟨j,hj⟩
  have h₀ := prefix_bound s i
  have h₁ := prefix_bound s j
  rw [hi] at h₀
  rw [hj] at h₁
  dsimp only at h₀ h₁
  have hv := h i (by omega)
  have hu := h j (by omega)
  rw [rotate_run] at hv hu
  cases r <;> cases q <;> simp [rotateState,hi,hj,sign,rotatePoint,weight] at hv hu <;> omega

theorem restore {r : Direction} (hs : EventuallyStandard (rotateState r s)) :
    EventuallyStandard s := by
  obtain ⟨T,v,hv,h⟩ := hs
  have h' := h.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  refine ⟨T,_,?_,h'⟩
  cases r <;> simp [inverseRotation,DiagonalDrift,rotatePoint] at hv ⊢ <;> omega

theorem ceiling (h : Far s q) (hh : Angle s q A)
    (hr : Angle (rotateState (Grid.roll q) s) (!q) B) :
    ∃ H, ∀ x y, A≤x → At s q x y → x+y≤H := by
  obtain ⟨a,b,ha,hb,hu⟩ := h (max A B)
  refine ⟨a+b+26,?_⟩
  intro x y hx hy
  obtain ⟨t,z,ht,hz,hv⟩ := h (max x (-b))
  have h0 := hh hx (by omega : x≤t) hy hv
  have h1 := hr (by omega : B≤ -b) (by omega : -b≤ -z)
    (transverse.mpr hu) (transverse.mpr hv)
  omega

theorem ridge (h : Far s q) (hh : Angle s q A)
    (hr : Angle (rotateState (Grid.roll q) s) (!q) B) :
    ∃ X L, ∀ x y, X≤x → At s q x y → L≤x+y ∧ x+y≤L+13 := by
  obtain ⟨H,hH⟩ := ceiling h hh hr
  let P := fun n : Nat => ∃ x y, A≤x ∧ At s q x y ∧ n=(H-(x+y)).toNat
  obtain ⟨a,b,ha,_,hu⟩ := h A
  obtain ⟨n,⟨x,y,hx,hy,hn⟩,hm⟩ := exists_first_nat P ⟨_,a,b,ha,hu,rfl⟩
  refine ⟨x,x+y-13,?_⟩
  intro t z ht hz
  have h0 := hh hx ht hy hz
  have h1 := hH x y hx hy
  have h2 := hH t z (by omega) hz
  have h3 : n≤(H-(t+z)).toNat := Nat.le_of_not_gt fun hg =>
    hm _ hg ⟨t,z,by omega,hz,rfl⟩
  omega

theorem capture (hf : FiniteSupport s.board) (he : East s)
    (hq : Far s q) (hh : Angle s q A)
    (hr : Angle (rotateState (Grid.roll q) s) (!q) B) : EventuallyStandard s := by
  obtain ⟨X,b,hb⟩ := ridge hq hh hr
  obtain ⟨T,hu⟩ := east_final he hb
  let r : Direction := if q then .west else .north
  have eq (p : Point) : weight (rotatePoint r p)=height q p := by
    unfold r
    cases q <;> simp [weight,rotatePoint,height,sign] <;> omega
  apply restore (r:=r)
  apply Twelve.Certified.span_thirteen_standard (finiteSupport_rotate hf r) b T
  intro n hn
  have hv : b≤height q (run s n).pos ∧ height q (run s n).pos≤b+13 :=
    hb _ _ (hu n hn) (by rw [At,sign_twice];exact ⟨n,rfl⟩)
  rw [rotate_run]
  simp only [rotateState,eq]
  exact hv

theorem rotate (hs : EventuallyStandard s) (r : Direction) :
    EventuallyStandard (rotateState r s) := by
  obtain ⟨T,v,hv,h⟩ := hs
  refine ⟨T,_,?_,h.rotate r⟩
  cases r <;> simp [DiagonalDrift,rotatePoint] at hv ⊢ <;> omega

end LangtonsAnt.Basin.Reed
