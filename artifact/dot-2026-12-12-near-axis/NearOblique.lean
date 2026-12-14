import NearLaws

/-!
# Near-axial width inequalities without a periodicity assumption
-/

namespace LangtonsAnt.NearAxis

def South (s : State) : Prop := ∀ Y : Int, ∃ t, (run s t).pos.2≤Y

def InStrip (a b L U : Int) (s : State) : Prop :=
  ∀ t, L≤a*(run s t).pos.1+b*(run s t).pos.2 ∧
    a*(run s t).pos.1+b*(run s t).pos.2≤U

variable {a b H D L U : Int} {s : State}

theorem south_cost {rev : Bool} (bar : Barrier H D)
    (ha : 0<a) (hb : 0≤b) (hf : FiniteSupport s.board) (hs : South s)
    (hstrip : ∀ t, L≤a*across rev (run s t).pos.1+b*(run s t).pos.2 ∧
      a*across rev (run s t).pos.1+b*(run s t).pos.2≤U) :
    cost a b H D≤U-L := by
  apply Int.le_of_not_gt
  intro hn
  obtain ⟨Y₀,hw,hwhite⟩ := FreshWedge.white_south hf
  let p := axisParity (rotateState .west s)
  obtain ⟨u,Y,hy,ha',hl,hu⟩ := placement ha hb L Y₀ (residual rev H p)
  have hp : 0≤p ∧ p<2 := by unfold p axisParity;omega
  obtain ⟨n,he⟩ := hs (Y-D)
  have hstart : (rotateState .west s).pos.1 < -Y := by
    change -s.pos.2 < -Y
    omega
  have hz : ∀ q : Point, -Y≤q.1 → (rotateState .west s).board q=false := by
    intro q hq
    apply hwhite (rotatePoint .east q)
    change -q.1≤Y₀
    omega
  have hlim : (run (rotateState .west s) n).pos.1 < -Y+D := by
    apply bar (B:=origin rev u H) hstart hz (alignment hp ha')
    intro t _ hlo hhi
    rw [rotate_run] at hlo hhi ⊢
    simp only [rotateState,rotatePoint] at hlo hhi ⊢
    exact slab_geometry ha hb hl hu hn (hstrip t).1 (hstrip t).2 (by omega) (by omega)
  rw [rotate_run] at hlim
  change -(run s n).pos.2 < -Y+D at hlim
  omega

theorem signed_cost (bar : Barrier H D) (ha : 0<a)
    (hf : FiniteSupport s.board) (hs : South s) (hstrip : InStrip a b L U s) :
    cost a b.natAbs H D≤U-L := by
  by_cases hb : 0≤b
  · rw [← Int.eq_natAbs_of_nonneg hb]
    exact south_cost (rev:=false) bar ha hb hf hs hstrip
  · have he : (b.natAbs:Int) = -b := by omega
    rw [he,show U-L= -L-(-U) by omega]
    apply south_cost (rev:=true) bar ha (by omega) hf hs
    intro t
    have := hstrip t
    simp only [across,↓reduceIte,Int.mul_neg,Int.neg_mul]
    omega

/-- A single strip enclosing any south-unbounded finite-support run
must satisfy the full piecewise linear bound. Slopes may have either
sign. No primitivity or ordering of the coefficients is needed. -/
theorem south_width (ha : 0<a) (hf : FiniteSupport s.board)
    (hs : South s) (hstrip : InStrip a b L U s) : bound a b≤U-L := by
  have := signed_cost ten ha hf hs hstrip
  have := signed_cost nine ha hf hs hstrip
  have := signed_cost eight ha hf hs hstrip
  simp only [bound]
  omega

end LangtonsAnt.NearAxis
