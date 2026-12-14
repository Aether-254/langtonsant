import ReturnShore

/-!
# Pointwise divergence on an exposed recurrent boundary

Global exposure is not needed. On either ray above a highest recurrent
row, eventual avoidance of the immediately adjacent upper row forces
pointwise growth of black support along the corresponding ray. There
is no assertion that such a highest or exposed row must exist.
-/
namespace LangtonsAnt.Returns

/-- The extra endpoint allows testing the first edge of either ray. -/
def Above (east : Bool) (x z : Int) : Prop := if east then x ≤ z else z ≤ x+1

def Roof (s : State) (east : Bool) (x y : Int) (T : Nat) :=
  ∀ t ≥ T, ∀ z, Above east x z → (run s t).pos ≠ (z,y+1)

variable {s : State} {east : Bool} {x y : Int} {T n : Nat}

theorem Roof.swap (h : Roof s east x y T) (hT : T < n) (m : Nat) :
    RaySwap s east x y n m := by
  intro i t ht ht' hc
  obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
  have ha : Above east x (edge east x i) := by cases east <;> simp [Above,edge] <;> omega
  have hb : Above east x (edge east x i+1) := by cases east <;> simp [Above,edge] <;> omega
  exact exposed_swap (s := run s j) hc
    (h j (by omega) _ ha) (h j (by omega) _ hb)
    (h (j+3) (by omega) _ ha) (h (j+3) (by omega) _ hb)

theorem Highest.shaded_cover (h : Highest s y) (hr : Roof s east x y T)
    (hn : T < n) {xs : List Point}
    (hx : ∀ p : Point, p.2 = y → Side east x p.1 → (run s n).board p = true → p ∈ xs)
    (k : Nat) :
    ∃ U, ∀ t ≥ U, ∀ ys : List Point,
      (∀ p : Point, p.2 = y → Side east x p.1 → Shade s east p →
        (run s t).board p = true → p ∈ ys) → k ≤ ys.length := by
  obtain ⟨m,hm⟩ := h.unbounded x n (xs.length + k + 2)
  refine ⟨n+m,fun t ht ys hy => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, t = n+j := ⟨t-n,by omega⟩
  have hu := traffic_mono s x y n (show m ≤ j by omega)
  have := (hr.swap hn j).painted_cover hx hy
  omega

theorem Highest.ray_cover (h : Highest s y) (hr : Roof s east x y T) (k : Nat) :
    ∃ U, ∀ t ≥ U, ∀ ys : List Point,
      (∀ p : Point, p.2 = y → Side east x p.1 →
        (run s t).board p = true → p ∈ ys) → k ≤ ys.length := by
  by_cases he : ∃ n > T, ∃ xs : List Point,
      ∀ p : Point, p.2 = y → Side east x p.1 → (run s n).board p = true → p ∈ xs
  · obtain ⟨n,hn,xs,hx⟩ := he
    obtain ⟨U,hU⟩ := h.shaded_cover hr hn hx k
    exact ⟨U,fun t ht ys hy => hU t ht ys (fun p hp hs _ => hy p hp hs)⟩
  · exact ⟨T+1,fun t ht ys hy => (he ⟨t,ht,ys,hy⟩).elim⟩

private theorem choose_marks (P : Point → Prop) (k : Nat)
    (h : ∀ xs : List Point, (∀ p, P p → p ∈ xs) → k ≤ xs.length) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length = k ∧ ∀ p ∈ xs, P p := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨xs,hd,hl,hx⟩ := ih fun ys hy => Nat.le_of_lt (h ys hy)
    have he : ∃ p, P p ∧ p ∉ xs := by
      apply Classical.byContradiction
      intro hn
      have hh := h xs fun p hp => Classical.byContradiction fun hm => hn ⟨p,hp,hm⟩
      omega
    obtain ⟨p,hp,hn⟩ := he
    refine ⟨p::xs,List.nodup_cons.mpr ⟨hn,hd⟩,by rw [List.length_cons,hl],fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | he
    · exact hp
    · exact hx q he

theorem Highest.shaded_marks (h : Highest s y) (hr : Roof s east x y T)
    (hf : FiniteSupport s.board) (k : Nat) :
    ∃ U, ∀ t ≥ U, ∃ xs : List Point, xs.Nodup ∧ xs.length = k ∧
      ∀ p ∈ xs, p.2 = y ∧ Side east x p.1 ∧ Shade s east p ∧ (run s t).board p = true := by
  obtain ⟨ys,hy⟩ := finiteSupport_run s hf (T+1)
  obtain ⟨U,hU⟩ := h.shaded_cover hr (show T < T+1 by omega)
    (fun p _ _ => hy p) k
  refine ⟨U,fun t ht => choose_marks _ _ (fun zs hz => hU t ht zs ?_)⟩
  exact fun p hp hs hh hb => hz p ⟨hp,hs,hh,hb⟩

theorem Highest.ray_marks (h : Highest s y) (hr : Roof s east x y T)
    (excluded : List Point) (k : Nat) :
    ∃ U, ∀ t ≥ U, ∃ xs : List Point, xs.Nodup ∧ xs.length = k ∧
      ∀ p ∈ xs, p.2 = y ∧ Side east x p.1 ∧ p ∉ excluded ∧ (run s t).board p = true := by
  obtain ⟨U,hU⟩ := h.ray_cover hr (k+excluded.length)
  refine ⟨U,fun t ht => choose_marks _ _ ?_⟩
  intro xs hx
  have hh := hU t ht (xs++excluded) (by
    intro p hp hs hb
    by_cases he : p ∈ excluded
    · exact List.mem_append.mpr (Or.inr he)
    · exact List.mem_append.mpr (Or.inl (hx p ⟨hp,hs,he,hb⟩)))
  rw [List.length_append] at hh;omega

/-- If the row has cofinally small black support on the chosen ray, the
next row must be hit arbitrarily late and arbitrarily far on that side. -/
theorem Highest.next_row (h : Highest s y) (b : Bool) (a : Int) (k : Nat)
    (small : ∀ U, ∃ t ≥ U, ∃ ys : List Point, ys.length ≤ k ∧
      ∀ p : Point, p.2 = y → Side b a p.1 → (run s t).board p = true → p ∈ ys)
    (T : Nat) (R : Int) :
    ∃ t ≥ T, ∃ z, Side b R z ∧ (run s t).pos = (z,y+1) := by
  apply Classical.byContradiction
  intro hn
  let l := if b then max a (R+1) else min a (R-1)
  have hr : Roof s b l y T := by
    intro t ht z hz he
    apply hn
    refine ⟨t,ht,z,?_,he⟩
    cases b <;> simp [Above,Side,l] at hz ⊢ <;> omega
  obtain ⟨U,hU⟩ := h.ray_cover hr (k+1)
  obtain ⟨t,ht,ys,hy,hm⟩ := small U
  have := hU t ht ys (by
    intro p hp hs hb
    apply hm p hp _ hb
    cases b <;> simp [Side,l] at hs ⊢ <;> omega)
  omega

/-- A *fixed* site of the eventual ceiling must recur; infinitely many
visits to the row at changing sites are not this hypothesis. -/
theorem ceiling_divergence (hp : ∃ x, Often s (x,y))
    (hc : ∀ j ≥ T, (run s j).pos.2 ≤ y)
    (b : Bool) (a : Int) (excluded : List Point) (k : Nat) :
    ∃ U, ∀ t ≥ U, ∃ xs : List Point, xs.Nodup ∧ xs.length = k ∧
      ∀ p ∈ xs, p.2 = y ∧ Side b a p.1 ∧ p ∉ excluded ∧ (run s t).board p = true := by
  have hh : Highest s y := by
    refine ⟨hp,fun p h => ?_⟩
    obtain ⟨j,hj,he⟩ := h T
    rw [← he];exact hc j hj
  apply hh.ray_marks (T := T) _ excluded k
  intro j hj z _ he
  have := hc j hj
  rw [he] at this
  simp only at this;omega

end LangtonsAnt.Returns
