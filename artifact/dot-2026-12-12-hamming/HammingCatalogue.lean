import HammingBall

/-!
# A polynomial bound on localized visits to a Hamming ball

Every discrepancy is within distance L of the current head. Anchor at
any localized visit; all discrepancies over all localized visits then
lie within distance L+k+1 of the same anchor. Enumerate lists of at
most k discrepancies in that square, and use board injectivity.
-/
namespace LangtonsAnt.Hamming
open LowBlack BoardTrace

private theorem uniform_flat {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem square_size (R : Nat) : (square R).length = (2*R+1)^2 := by
  let cs := (List.range (2*R+1)).map fun i : Nat => (i:Int)-R
  have hc : cs.length = 2*R+1 := by simp [cs]
  change (cs.flatMap fun x => cs.map fun y => (x,y)).length = _
  rw [uniform_flat cs (fun x => cs.map fun y => (x,y)) cs.length (fun _ => List.length_map _),hc,Nat.pow_two]

private def catalogue (xs : List Point) : Nat → List (List Point)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap (fun p => (catalogue xs k).map (fun ys => p::ys))

private theorem catalogue_size (xs : List Point) (k : Nat) :
    (catalogue xs k).length ≤ (xs.length+1)^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hm := Nat.mul_le_mul_left xs.length ih
    have hp : 0 < (xs.length+1)^k := Nat.pow_pos (by omega)
    rw [catalogue,List.length_cons,uniform_flat xs (fun p => (catalogue xs k).map (fun ys => p::ys))
      (catalogue xs k).length (fun _ => List.length_map _),Nat.pow_succ,Nat.mul_comm _ (xs.length+1),Nat.succ_mul]
    omega

private theorem mem_catalogue {xs ys : List Point} {k : Nat}
    (h : ys ⊆ xs) (hl : ys.length ≤ k) : ys ∈ catalogue xs k := by
  induction k generalizing ys with
  | zero =>
    have := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    simp [this,catalogue]
  | succ k ih =>
    cases ys with
    | nil => simp [catalogue]
    | cons y ys =>
      rw [catalogue,List.mem_cons]
      have hy : ys ⊆ xs := fun _ hp => h (List.mem_cons.mpr (Or.inr hp))
      rw [List.length_cons] at hl
      exact Or.inr (List.mem_flatMap.mpr ⟨y,h (by simp),
        List.mem_map.mpr ⟨ys,ih hy (by omega),rfl⟩⟩)

private def toggle (c : Board) (xs : List Point) : Board :=
  fun p => if p ∈ xs then !(c p) else c p

private theorem catalogue_hit {c : Board} {k : Nat} {s : State} {xs : List Point}
    (h : Ball c k s) (hc : Covers s.board c xs) :
    s.board ∈ (catalogue xs k).map (toggle c) := by
  obtain ⟨ys,hl,hy⟩ := h
  let zs := ys.filter (fun p => decide (s.board p ≠ c p))
  have hm (p : Point) : p ∈ zs ↔ s.board p ≠ c p :=
    ⟨fun hp => of_decide_eq_true (List.mem_filter.mp hp).2,
      fun hp => List.mem_filter.mpr ⟨hy p hp,decide_eq_true hp⟩⟩
  have hs : zs ⊆ xs := fun p hp => hc p ((hm p).mp hp)
  refine List.mem_map.mpr ⟨zs,mem_catalogue hs (Nat.le_trans (List.length_filter_le _ _) hl),?_⟩
  funext p
  rw [toggle]
  simp only [hm]
  cases s.board p <;> cases c p <;> decide

def localBound (k L : Nat) : Nat := ((2*(L+k+1)+1)^2+1)^k

/-- Independent of the center, seed, interval location, and length. -/
theorem local_count (c : Board) (k L : Nat) (s : State) (n : Nat) :
    count (Localized c k L) s n ≤ localBound k L := by
  let ts := slots (Localized c k L) s n
  by_cases he : ts = []
  · change ts.length ≤ _
    simp [he]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil ts he
  have h₀ := (mem_slots.mp hi).2.1
  let p := (run s i).pos
  let xs := (square (L+k+1)).map (addPoint p)
  let f (j : Nat) := (run s j).board
  have hs : ts.map f ⊆ (catalogue xs k).map (toggle c) := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨h₁,h₂⟩ := (mem_slots.mp hj).2
    apply catalogue_hit h₁
    intro q hq
    have hn := h₂ q hq
    have hm : Near (k+1) (run s j).pos p := heads h₀ h₁
    unfold Near at hm hn
    exact List.mem_map.mpr ⟨subPoint q p,
      mem_square (by simp only [subPoint];omega) (by simp only [subPoint];omega),
      addPoint_subPoint _ _⟩
  have hd : ts.Nodup := List.nodup_range.filter _
  have hf : (ts.map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact (List.nodup_iff_pairwise_ne.mp hd).map f
      (fun _ _ hne heq => hne (board_injective s heq))
  have hl := hf.length_le_of_subset hs
  rw [List.length_map,List.length_map] at hl
  have hu := catalogue_size xs k
  unfold xs at hu
  rw [List.length_map,square_size] at hu
  exact Nat.le_trans hl hu

end LangtonsAnt.Hamming
