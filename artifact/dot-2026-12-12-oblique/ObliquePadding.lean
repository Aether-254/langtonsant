import ObliqueAlphabet

/-! Complete fresh-half-plane signatures form a prefix-free code.
Padding to the exact maximum length is therefore lossless. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

variable {s t : State} {X : Int} {a b : Board} {xs ys : List Int}

theorem stay_vs_exit (h : Agrees X s t) (hs : ∀ k, East X (run s k)) {n : Nat}
    (ht : Exit X t n) : False := by
  have he := (prefix_agrees h n (fun i _ => hs i)).1
  exact ht.outside (by unfold East; rw [← he]; exact hs _)

theorem replay_equal_of_common (hb : Boards X a b)
    (hs : Replay X a xs s) (ht : Replay X b ys t)
    (zs ws : List Int) (he : xs ++ zs = ys ++ ws) : xs = ys := by
  induction hs generalizing b ys t with
  | last ent stay =>
    cases ht with
    | last ent' _ =>
      simp only [List.cons_append, List.cons.injEq] at he
      rw [he.1]
    | more ent' ext' _ =>
      simp only [List.cons_append, List.cons.injEq] at he
      cases he.1
      exact (stay_vs_exit (ent.agrees hb ent') stay ext').elim
  | more ent ext _ ih =>
    cases ht with
    | last ent' stay =>
      simp only [List.cons_append, List.cons.injEq] at he
      cases he.1
      exact (stay_vs_exit (ent'.agrees hb.symm ent) stay ext).elim
    | more ent' ext' tail' =>
      simp only [List.cons_append, List.cons.injEq] at he
      cases he.1
      have h0 := ent.agrees hb ent'
      cases equal_exit h0 ext ext'
      have ht := ih ((prefix_agrees h0 _ ext.inside).2.2) tail' (by
        simp only [List.cons_append, List.cons.injEq]; exact he.2)
      rw [ht]

def blocks (A : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | k+1 => A.flatMap (fun a => (blocks A k).map (a :: ·))

theorem blocks_length (A : List Int) (k : Nat) : (blocks A k).length = A.length^k := by
  have helper (l : List Int) (m : Nat) : (l.map (fun _ => m)).sum = l.length*m := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks, List.length_flatMap, List.length_map, helper, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_blocks {A : List Int} {k : Nat} (hl : xs.length = k)
    (hm : ∀ x ∈ xs, x ∈ A) : xs ∈ blocks A k := by
  induction xs generalizing k with
  | nil => simp [← hl, blocks]
  | cons x xs ih =>
    subst k
    rw [List.length_cons, blocks]
    exact List.mem_flatMap.mpr ⟨x, hm x (by simp), List.mem_map.mpr
      ⟨xs, ih rfl (fun y hy => hm y (by simp [hy])),rfl⟩⟩

theorem word_spec {A : List Int} {k : Nat} (h : xs ∈ words A k) :
    xs.length ≤ k ∧ ∀ x ∈ xs, x ∈ A := by
  induction k generalizing xs with
  | zero => simp [words] at h; simp [h]
  | succ k ih =>
    rw [words, List.mem_cons] at h
    rcases h with h | h
    · simp [h]
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hl,hm⟩ := ih hys
    exact ⟨Nat.succ_le_succ hl,fun y hh => (List.mem_cons.mp hh).elim
      (fun he => he.symm ▸ hx) (hm y)⟩

def padding (xs : List Int) (k : Nat) := List.replicate (k-xs.length) (xs.headD 0)

theorem pad_mem {A : List Int} {k : Nat} (h : xs ∈ words A k) (hn : xs ≠ []) :
    xs ++ padding xs k ∈ blocks A k := by
  obtain ⟨hl,hm⟩ := word_spec h
  apply mem_blocks
  · rw [List.length_append, padding, List.length_replicate]; omega
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hm y hy
  · have he := (List.mem_replicate.mp hy).2
    rw [he]
    apply hm
    cases xs <;> simp_all

end LangtonsAnt.Oblique
