import ReturnDrops

/-!
# Endpoint cost of exposed traffic

Two discrepancies are needed per traversal, one to either side.
The board differs from the particle representation only through a
possible pending horizontal arrival at the head. With matching endpoint
positions even this correction disappears from the Hamming estimate.
-/
namespace LangtonsAnt.Returns
variable {s : State} {east : Bool} {x y : Int} {T n : Nat} {xs ys : List Point}

/-- The checker class required of a newly painted discrepancy, away
from the initial and final heads. -/
def Shade (s : State) (east : Bool) (p : Point) :=
  if east then axisParity s ≠ weight p % 2 else axisParity s = weight p % 2

theorem Drop.ne {u v : State} {p : Point} (h : Drop east u v p) :
    particle u p ≠ particle v p := by
  unfold Drop at h;split at h <;> omega

theorem Drop.painted {p : Point} (h : Drop east (run s T) (run s (T+n)) p)
    (hb : (run s T).board p = false) (hs : (run s T).pos ≠ p)
    (ht : (run s (T+n)).pos ≠ p) :
    Shade s east p ∧ (run s (T+n)).board p = true := by
  cases east <;> by_cases he : axisParity s = weight p % 2 <;>
    cases hd : (run s (T+n)).board p <;>
      simp [Drop,particle,hs,ht,axisParity_run,he,bit,hb,hd,Shade] at h ⊢

theorem RaySwap.painted_cover (h : RaySwap s east x y T n)
    (hx : ∀ p : Point, p.2 = y → Side east x p.1 → (run s T).board p = true → p ∈ xs)
    (hy : ∀ p : Point, p.2 = y → Side east x p.1 → Shade s east p →
      (run s (T+n)).board p = true → p ∈ ys) :
    traffic s x y T n ≤ xs.length + ys.length + 2 := by
  obtain ⟨zs,hd,hl,hm⟩ := h.witnesses
  have hc : zs ⊆ (run s T).pos :: (run s (T+n)).pos :: (xs++ys) := by
    intro p hp
    obtain ⟨hs,hu,hv⟩ := hm p hp
    rw [List.mem_cons,List.mem_cons,List.mem_append]
    by_cases ha : (run s T).pos = p
    · exact Or.inl ha.symm
    right
    by_cases hb : (run s (T+n)).pos = p
    · exact Or.inl hb.symm
    right
    cases he : (run s T).board p with
    | true => exact Or.inl (hx p hs hu he)
    | false =>
      obtain ⟨hz,ht⟩ := hv.painted he ha hb
      exact Or.inr (hy p hs hu hz ht)
  have := hd.length_le_of_subset hc
  simp only [List.length_cons,List.length_append] at this;omega

theorem two_sided_cost (h : ∀ b, RaySwap s b x y T n)
    (hx : ∀ p : Point, p.2 = y → particle (run s T) p ≠ particle (run s (T+n)) p → p ∈ xs) :
    2 * traffic s x y T n ≤ xs.length := by
  obtain ⟨ls,hd,hl,hm⟩ := (h false).witnesses
  obtain ⟨rs,he,hr,hn⟩ := (h true).witnesses
  have hu : (ls++rs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,he,fun p hp q hq hpq => ?_⟩
    subst q
    have ha : p.1 ≤ x := (hm p hp).2.1
    have hb : x < p.1 := (hn p hq).2.1
    omega
  have hc : ls++rs ⊆ xs := by
    intro p hp
    rcases List.mem_append.mp hp with ha | ha
    · exact hx p (hm p ha).1 (hm p ha).2.2.ne
    · exact hx p (hn p ha).1 (hn p ha).2.2.ne
  have := hu.length_le_of_subset hc
  rw [List.length_append] at this;omega

theorem board_cost (h : ∀ b, RaySwap s b x y T n)
    (hx : ∀ p : Point, p.2 = y → (run s T).board p ≠ (run s (T+n)).board p → p ∈ xs) :
    2 * traffic s x y T n ≤ xs.length + 2 := by
  let zs := (run s T).pos :: (run s (T+n)).pos :: xs
  have he : zs.length = xs.length + 2 := rfl
  rw [← he]
  apply two_sided_cost h
  intro p hy hp
  unfold zs
  rw [List.mem_cons,List.mem_cons]
  by_cases ha : (run s T).pos = p
  · exact Or.inl ha.symm
  right
  by_cases hb : (run s (T+n)).pos = p
  · exact Or.inl hb.symm
  right;apply hx p hy
  intro heq
  apply hp
  simp only [particle,ha,hb,axisParity_run,heq]

theorem board_cost_exact (h : ∀ b, RaySwap s b x y T n)
    (hm : ∀ p : Point, p.2 = y → ((run s T).pos = p ↔ (run s (T+n)).pos = p))
    (hx : ∀ p : Point, p.2 = y → (run s T).board p ≠ (run s (T+n)).board p → p ∈ xs) :
    2 * traffic s x y T n ≤ xs.length := by
  apply two_sided_cost h
  intro p hy hp
  apply hx p hy
  intro heq
  apply hp
  simp only [particle,hm p hy,axisParity_run,heq]

theorem ceiling_swap (h : ∀ j, T ≤ j → j ≤ T+n+2 → (run s j).pos.2 ≤ y) (b : Bool) :
    RaySwap s b x y (T+1) n := by
  intro i t h₀ h₁ hc
  have he := ceiling_exposed s (edge b x i) y 1 T n h 0 (by decide) t h₀ h₁
  rw [Int.ofNat_zero,Int.add_zero] at he
  exact he hc

/-- The Hamming bound uses only the ceiling row, independently of
the horizontal range and the rest of either endpoint board. -/
theorem ceiling_hamming (h : ∀ j, T ≤ j → j ≤ T+n+2 → (run s j).pos.2 ≤ y)
    (hx : ∀ p : Point, p.2 = y →
      (run s (T+1)).board p ≠ (run s (T+1+n)).board p → p ∈ xs) :
    2 * traffic s x y (T+1) n ≤ xs.length + 2 :=
  board_cost (ceiling_swap h) hx

end LangtonsAnt.Returns
