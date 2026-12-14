import PowerRanks

/-!
# Offshoots from a monotone chain

Any sufficiently long north-west path from a middle anchor crosses each of
many rank gaps, unless the entire chain already spans a long distance.
-/

namespace LangtonsAnt.RangePower

/-- A path through the set A; consecutive witnesses need not be adjacent in
the time order of a walk that generated A. -/
inductive Offshoot (A : List Point) : Point → Nat → Prop
  | here {p : Point} : p ∈ A → Offshoot A p 0
  | next {p q : Point} {r : Nat} : p ∈ A → NW p q → Offshoot A q r → Offshoot A p (r+1)

variable {A : List Point} {p : Point} {f : Nat → Point} {k i d D W : Nat}

theorem Offshoot.cross (h : Offshoot A p W) (hf : Ladder f k)
    (hstart : gap f k p ≤ d)
    (hend : ∀ q : Point, q.1 ≤ p.1 → p.2 ≤ q.2 →
      p.1-q.1+(q.2-p.2)=W → d ≤ gap f k q) :
    ∃ q ∈ A, q.1 ≤ p.1 ∧ p.2 ≤ q.2 ∧ gap f k q = d := by
  induction h with
  | @here p hp =>
    have := hend p (Int.le_refl _) (Int.le_refl _) (by omega)
    exact ⟨p,hp,Int.le_refl _,Int.le_refl _,by omega⟩
  | @next p q r hp hn _ ih =>
    by_cases he : gap f k p = d
    · exact ⟨p,hp,Int.le_refl _,Int.le_refl _,he⟩
    have hu := hf.nw hn
    have hend' : ∀ z : Point, z.1 ≤ q.1 → q.2 ≤ z.2 →
        q.1-z.1+(z.2-q.2)=r → d ≤ gap f k z := by
      intro z hx hy hz
      apply hend <;> unfold NW at hn <;> omega
    obtain ⟨z,hz,hx,hy,hg⟩ := ih (by omega) hend'
    exact ⟨z,hz,by unfold NW at hn;omega,by unfold NW at hn;omega,hg⟩

private theorem sandwich (h : Ladder f k) (hi : i ≤ k)
    (hx : p.1 ≤ (f i).1) (hy : (f i).2 ≤ p.2) :
    rx f k p ≤ i+1 ∧ i+1 ≤ ry f k p := by
  obtain ⟨h₁,h₂⟩ := h.at_anchor hi
  constructor
  · rw [← h₁]; exact rank_mono _ _ hx
  · rw [← h₂]; exact rank_mono _ _ hy

/-- Middle anchors force many witness points in the same half-open slab.
One point may serve several anchors, but their ranks differ by at most d. -/
theorem Ladder.realize (h : Ladder f (4*D))
    (hspan : weight (f (4*D)) - weight (f 0) < W)
    (hi : D ≤ i) (hj : i < 3*D) (ho : Offshoot A (f i) W) (hd : d<D) :
    ∃ q ∈ A, (f 0).1 < q.1 ∧ q.1 ≤ (f (4*D)).1 ∧
      gap f (4*D) q = d ∧ rx f (4*D) q ≤ i+1 ∧ i+1 ≤ ry f (4*D) q := by
  have hik : i ≤ 4*D := by omega
  obtain ⟨hix,hiy⟩ := h.mono hik (Nat.le_refl _)
  obtain ⟨_,h0y⟩ := h.mono (Nat.zero_le _) hik
  have hstart : gap f (4*D) (f i) ≤ d := by
    obtain ⟨hx,hy⟩ := h.at_anchor hik
    simp [gap,hx,hy]
  have hleft : ∀ q : Point, q.1 ≤ (f 0).1 → (f i).2 ≤ q.2 → D ≤ gap f (4*D) q := by
    intro q hx hy
    have hu : rx f (4*D) q ≤ rx f (4*D) (f 0) := rank_mono _ _ hx
    have hv : ry f (4*D) (f i) ≤ ry f (4*D) q := rank_mono _ _ hy
    rw [(h.at_anchor (Nat.zero_le _)).1] at hu
    rw [(h.at_anchor hik).2] at hv
    unfold gap; omega
  have hend : ∀ q : Point, q.1 ≤ (f i).1 → (f i).2 ≤ q.2 →
      (f i).1-q.1+(q.2-(f i).2)=W → d ≤ gap f (4*D) q := by
    intro q hx hy hw
    by_cases he : q.1 ≤ (f 0).1
    · exact Nat.le_trans (by omega) (hleft q he hy)
    have ht : (f (4*D)).2 ≤ q.2 := by unfold weight at hspan; omega
    have hu := (sandwich h hik hx hy).1
    have hv : ry f (4*D) (f (4*D)) ≤ ry f (4*D) q := rank_mono _ _ ht
    rw [(h.at_anchor (Nat.le_refl _)).2] at hv
    unfold gap; omega
  obtain ⟨q,hq,hx,hy,hg⟩ := ho.cross h hstart hend
  have hl : (f 0).1 < q.1 := by
    apply Int.lt_of_not_ge
    intro he
    have := hleft q he hy
    omega
  exact ⟨q,hq,hl,Int.le_trans hx hix,hg,sandwich h hik hx hy⟩

end LangtonsAnt.RangePower
