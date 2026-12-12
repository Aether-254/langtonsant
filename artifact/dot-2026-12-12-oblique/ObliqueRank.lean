import DiagonalStripFiniteCandidates

/-!
# Bounded northeast comparability

No affine strip is assumed. The geometric hypothesis compares two
positions of the orbit only if one lies weakly northeast of the other;
the order in which they are visited is immaterial. A horizontal unit
has price r+1 and a vertical unit has price one.
-/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

def NE (p q : Point) := p.1 ≤ q.1 ∧ p.2 ≤ q.2

theorem NE.refl (p : Point) : NE p p := ⟨Int.le_refl _, Int.le_refl _⟩

theorem NE.trans {p q u : Point} (h : NE p q) (h' : NE q u) : NE p u :=
  ⟨Int.le_trans h.1 h'.1, Int.le_trans h.2 h'.2⟩

def cost (r : Nat) (p : Point) := ((r : Int)+1) * p.1 + p.2

theorem cost_mono {p q : Point} (r : Nat) (h : NE p q) : cost r p ≤ cost r q :=
  Int.add_le_add (Int.mul_le_mul_of_nonneg_left h.1 (by omega)) h.2

theorem cost_neg (r : Nat) (p : Point) : cost r (rotatePoint .south p) = -cost r p := by
  change ((r : Int)+1) * (-p.1) + -p.2 = -(((r : Int)+1)*p.1+p.2)
  rw [Int.mul_neg]
  omega

def seen (s : State) (p : Point) := ∃ n, (run s n).pos = p

def Cone (s : State) (r W : Nat) : Prop :=
  ∀ p q, seen s p → seen s q → NE p q → cost r q ≤ cost r p + W

theorem seen_at (s : State) (i : Nat) : seen s (run s i).pos := ⟨i,rfl⟩

theorem seen_neg {s : State} {p : Point} (h : seen (rotateState .south s) p) :
    seen s (rotatePoint .south p) := by
  obtain ⟨i, rfl⟩ := h
  rw [rotate_run]
  exact ⟨i, Prod.ext (by change _ = - -_; omega) (by change _ = - -_; omega)⟩

theorem Cone.half_turn {s : State} {r W : Nat} (h : Cone s r W) :
    Cone (rotateState .south s) r W := by
  intro p q hp hq hn
  have he : NE (rotatePoint .south q) (rotatePoint .south p) := by
    change -q.1 ≤ -p.1 ∧ -q.2 ≤ -p.2
    unfold NE at hn
    omega
  have hh := h _ _ (seen_neg hq) (seen_neg hp) he
  rw [cost_neg, cost_neg] at hh
  omega

theorem attained_max (p : Nat → Prop) (W : Nat) (h0 : p 0) (hw : ∀ n, p n → n ≤ W) :
    ∃ m, p m ∧ ∀ n, p n → n ≤ m := by
  induction W with
  | zero => exact ⟨0,h0,hw⟩
  | succ W ih =>
    by_cases h : p (W+1)
    · exact ⟨W+1,h,hw⟩
    · apply ih
      intro n hn
      have he := hw n hn
      by_cases hx : n = W+1
      · subst n; contradiction
      · omega

structure Rank (s : State) (r W : Nat) (f : Point → Nat) : Prop where
  bounded : ∀ p, seen s p → f p ≤ W
  raises : ∀ p q, seen s p → seen s q → NE p q →
    (f p : Int) + cost r q ≤ (f q : Int) + cost r p

/-- An intrinsic bounded rank, valid even when there is no common
upper or lower affine wall. Ranks strictly increase up each column. -/
theorem Cone.rank {s : State} {r W : Nat} (h : Cone s r W) : ∃ f, Rank s r W f := by
  let d := fun p (i : Nat) => ∃ a, seen s a ∧ NE a p ∧ cost r p = cost r a + i
  have hh (p : Point) : ∃ j, seen s p → d p j ∧ ∀ n, d p n → n ≤ j := by
    by_cases hp : seen s p
    · have hz : d p 0 := ⟨p, hp, NE.refl p, by simp⟩
      have hw (i : Nat) (hi : d p i) : i ≤ W := by
        obtain ⟨a,ha,he,hd⟩ := hi
        have hb := h a p ha hp he
        omega
      obtain ⟨j,hj⟩ := attained_max (d p) W hz hw
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  let f := fun p => Classical.choose (hh p)
  have hf (p : Point) (hp : seen s p) : d p (f p) ∧ ∀ n, d p n → n ≤ f p :=
    Classical.choose_spec (hh p) hp
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    obtain ⟨a,ha,he,hd⟩ := (hf p hp).1
    have hb := h a p ha hp he
    omega
  · intro p q hp hq hn
    obtain ⟨a,ha,he,hd⟩ := (hf p hp).1
    have hm := cost_mono r (he.trans hn)
    have hl := (hf q hq).2 (cost r q - cost r a).toNat ⟨a,ha,he.trans hn,by omega⟩
    omega

theorem Rank.half_turn {s : State} {r W : Nat} {f : Point → Nat} (h : Rank s r W f) :
    Rank (rotateState .south s) r W (fun p => W - f (rotatePoint .south p)) := by
  constructor
  · exact fun _ _ => Nat.sub_le _ _
  · intro p q hp hq hn
    have he : NE (rotatePoint .south q) (rotatePoint .south p) := by
      change -q.1 ≤ -p.1 ∧ -q.2 ≤ -p.2
      unfold NE at hn
      omega
    have hh := h.raises _ _ (seen_neg hq) (seen_neg hp) he
    have hp' := h.bounded _ (seen_neg hp)
    have hq' := h.bounded _ (seen_neg hq)
    rw [cost_neg, cost_neg] at hh
    omega

end LangtonsAnt.Oblique
