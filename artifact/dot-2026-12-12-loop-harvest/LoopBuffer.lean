import LoopSelect

/-!
# The change sets of nonconsecutive blocks are disjoint

Thin again so the next starting index is large enough to request all
sites queried through the beginning of this block. Agreement on this
finite past is required one block later. We make no such claim about
changes to sites visited in the immediately preceding block.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
noncomputable section

/-- Every change in block k+1 is at a site unqueried before block k. -/
def LagOne (s : State) (b : Nat → Nat) : Prop :=
  ∀ k, ∀ t < b k, (run s (b (k+1))).board (run s t).pos =
    (run s (b (k+2))).board (run s t).pos

variable {s : State} {p : Point} {c L : Nat}

private def remember (s : State) (K : Nat → List Point) (i : Nat) :=
  K i ++ (List.range i).map (fun t => (run s t).pos)

private def leap (b B : Nat → Nat) : Nat → Nat
  | 0 => B 0
  | k+1 => leap b B k + 1 + b (leap b B k) + B (k+1)

private theorem fixed {f : Nat → Nat} {i m n : Nat} (h : ∀ j ≥ i, f j = f (j+1))
    (hm : i ≤ m) (hn : m ≤ n) : f m = f n := by
  induction n with
  | zero => rw [show m=0 by omega]
  | succ n ih =>
    by_cases he : m=n+1
    · rw [he]
    · exact (ih (by omega)).trans (h n (by omega))

theorem Screen.buffered {F : Nat → Prop} (h : Screen s p c L F) (B : Nat → Nat) (K : Nat → List Point)
    (u : (Nat → Point) → Nat → Nat → Nat) (U : (Nat → Point) → Nat → Nat)
    (hu : ∀ q i j, u q i j ≤ U q i) :
    ∃ (q : Nat → Point) (b : Nat → Nat), (∀ k, F (b k)) ∧ Chain s p c L B K q b ∧ LagOne s b ∧
      ∀ k, ∀ i ≤ k, u q i (b k) = u q i (b (k+1)) := by
  obtain ⟨q,b,hF,hb,he⟩ := h.monitored id (remember s K) u U hu
  let a := leap b B
  have ha (k : Nat) : a k < a (k+1) := by
    unfold a
    rw [leap]
    omega
  have hv (k : Nat) : B k ≤ id (a k) := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_add_left _ _
  have hl (k : Nat) : k ≤ a k := by have := clocks ha (Nat.zero_le k);omega
  have hh := hb.select ha hv
  refine ⟨q,b ∘ a,fun k => hF (a k),⟨hh.rooted,hh.grows,hh.back,hh.pose,hh.quota,hh.active,hh.compare,?_⟩,?_,?_⟩
  · intro k i hi z hz
    apply hh.stable k i hi z
    rcases List.mem_cons.mp hz with hq | hm
    · exact List.mem_cons.mpr (Or.inl hq)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  · intro k t ht
    have hi : b (a k) ≤ a (k+1) := by
      unfold a
      rw [leap]
      omega
    apply ((hb.over (ha (k+1))).2 (b (a k)) hi).2.2 (run s t).pos
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩))
  · intro k i hi
    exact fixed (f:=fun j => u q i (b j)) (fun j hj => he j i hj)
      (Nat.le_trans hi (hl k)) (Nat.le_of_lt (ha k))

theorem Rich.buffered (h : Rich s p c L) (B : Nat → Nat) (K : Nat → List Point)
    (u : (Nat → Point) → Nat → Nat → Nat) (U : (Nat → Point) → Nat → Nat)
    (hu : ∀ q i j, u q i j ≤ U q i) :
    ∃ q b, Chain s p c L B K q b ∧ LagOne s b ∧
      ∀ k, ∀ i ≤ k, u q i (b k) = u q i (b (k+1)) := by
  obtain ⟨q,b,_,hx⟩ := h.screen.buffered B K u U hu
  exact ⟨q,b,hx⟩

end
end LangtonsAnt.RangePower.Patch.Loop
