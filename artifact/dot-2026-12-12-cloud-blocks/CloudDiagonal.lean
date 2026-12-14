import CloudOften

/-!
# Diagonal extraction for countably many natural-number deficits

Select cuts so all the coordinates currently being tracked can be
subtracted *without* weakening an inequality. A coordinate need not
have any global upper bound.
-/

namespace LangtonsAnt.RangePower.Patch
noncomputable section

private def Asc (f : Nat → Nat) : Prop := ∀ k, f k < f (k+1)

variable {f : Nat → Nat} {i j : Nat}

private theorem Asc.weaken (h : Asc f) (hij : i ≤ j) : f i ≤ f j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (h _))

private theorem Asc.strict (h : Asc f) (hij : i < j) : f i < f j :=
  Nat.lt_of_lt_of_le (h i) (h.weaken hij)

private theorem Asc.distance (h : Asc f) (hi : i ≤ j) : f i + j ≤ f j + i := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];exact Nat.le_refl _
    · have := ih (by omega);have := h j;omega

private theorem Asc.lower (h : Asc f) (i : Nat) : i ≤ f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := h i;omega

private def tailIndex (f : Nat → Nat) (N : Nat) :=
  N + Classical.choose (least_index (fun j => f (N+j)))

private theorem tail_min (hi : i ≤ j) : f (tailIndex f i) ≤ f j := by
  have hh := Classical.choose_spec (least_index (fun u => f (i+u))) (j-i)
  rwa [Nat.add_sub_of_le hi] at hh

private def thin (f : Nat → Nat) : Nat → Nat
  | 0 => tailIndex f 0
  | k+1 => tailIndex f (thin f k + 1)

private theorem thin_asc (f : Nat → Nat) : Asc (thin f) := by
  intro k
  exact Nat.le_add_right (thin f k + 1) _

private theorem thin_mono (hi : i ≤ j) : f (thin f i) ≤ f (thin f j) := by
  have hm := (thin_asc f).weaken hi
  cases i with
  | zero => exact tail_min (Nat.zero_le _)
  | succ i =>
    exact tail_min (Nat.le_trans (show thin f i + 1 ≤ thin f (i+1) from thin_asc f i) hm)

private def rows (d : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | k+1 => (rows d k) ∘ thin (d k ∘ rows d k)

private theorem rows_asc (d : Nat → Nat → Nat) (k : Nat) : Asc (rows d k) := by
  induction k with
  | zero => exact fun _ => Nat.lt_succ_self _
  | succ k ih => exact fun j => ih.strict (thin_asc (d k ∘ rows d k) j)

private theorem rows_mono (d : Nat → Nat → Nat) {a b : Nat} (hi : i < j) (ha : a ≤ b) :
    d i (rows d j a) ≤ d i (rows d j b) := by
  induction j generalizing a b with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · rw [he];exact thin_mono (f:=d j ∘ rows d j) ha
    · exact ih (by omega) ((thin_asc (d j ∘ rows d j)).weaken ha)

private theorem embeds (d : Nat → Nat → Nat) (hi : i ≤ j) (a : Nat) :
    ∃ b ≥ a, rows d j a = rows d i b := by
  induction j generalizing a with
  | zero => exact ⟨a,Nat.le_refl _,by rw [show i=0 by omega]⟩
  | succ j ih =>
    by_cases he : i=j+1
    · exact ⟨a,Nat.le_refl _,by rw [he]⟩
    obtain ⟨b,hb,hu⟩ := ih (by omega) (thin (d j ∘ rows d j) a)
    exact ⟨b,Nat.le_trans ((thin_asc _).lower _) hb,hu⟩

private def skip (R : Nat → Nat) : Nat → Nat
  | 0 => R 0
  | k+1 => skip R k + 1 + R (k+1)

/-- For arbitrary lower bounds R and a growing list of coordinates
i < w k, there is one diagonal subsequence along which none of these
coordinates decreases between cuts k and k+1. -/
theorem diagonal (d : Nat → Nat → Nat) (R w : Nat → Nat) (hw : ∀ k, w k ≤ w (k+1)) :
    ∃ a : Nat → Nat, (∀ k, R k ≤ a k) ∧ (∀ k, a k + R (k+1) < a (k+1)) ∧
      ∀ k, ∀ i < w k, d i (a k) ≤ d i (a (k+1)) := by
  refine ⟨fun k => rows d (w k) (skip R k),?_,?_,?_⟩
  · intro k
    apply Nat.le_trans _ ((rows_asc d _).lower _)
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_add_left _ _
  · intro k
    obtain ⟨b,hb,he⟩ := embeds d (hw k) (skip R (k+1))
    dsimp only
    rw [he]
    have hu := (rows_asc d (w k)).distance (i:=skip R k) (j:=b) (by rw [skip] at hb;omega)
    rw [skip] at hb
    omega
  · intro k i hi
    obtain ⟨b,hb,he⟩ := embeds d (hw k) (skip R (k+1))
    dsimp only
    rw [he]
    exact rows_mono d hi (Nat.le_trans (Nat.le_of_lt (Nat.le_add_right (skip R k + 1) _)) hb)

/-- Splitting [0,b) at a does not incur an endpoint charge. -/
def Additive (C : Nat → Nat → Nat) : Prop :=
  ∀ a b, a ≤ b → C 0 b = C 0 a + C a (b-a)

theorem Additive.mul {C : Nat → Nat → Nat} (h : Additive C) (K : Nat) :
    Additive (fun T n => K * C T n) := by
  intro a b hab
  dsimp only
  rw [h a b hab,Nat.mul_add]

private def cuts (N a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => N (a k)

/-- Turn increasingly many simultaneous prefix bounds into exact,
gapless block bounds. C controls block size; w counts the tracked
inequalities; B prescribes arbitrary lower bounds on the C-cost. -/
theorem partition (C : Nat → Nat → Nat) (L R : Nat → Nat → Nat → Nat)
    (N B w : Nat → Nat) (hc : Additive C)
    (hl : ∀ i, Additive (L i)) (hr : ∀ i, Additive (R i))
    (hn : ∀ k, N k < N (k+1)) (hg : ∀ k, C 0 (N k) < C 0 (N (k+1)))
    (hw : ∀ i j, i ≤ j → w i ≤ w j)
    (h : ∀ k, ∀ i < w k, L i 0 (N k) ≤ R i 0 (N k)) :
    ∃ b : Nat → Nat, b 0 = 0 ∧ ∀ k, b k < b (k+1) ∧
      B k < C (b k) (b (k+1)-b k) ∧
      ∀ i < w k, L i (b k) (b (k+1)-b k) ≤ R i (b k) (b (k+1)-b k) := by
  let d (i k : Nat) := R i 0 (N k) - L i 0 (N k)
  obtain ⟨a,ha,hs,hd⟩ := diagonal d (fun k => B k+k+1) (fun k => w (k+1))
    (fun k => hw _ _ (Nat.le_succ _))
  have hu : Asc N := hn
  have hv : Asc (fun k => C 0 (N k)) := hg
  refine ⟨cuts N a,rfl,?_⟩
  intro k
  cases k with
  | zero =>
    have hN := hu.lower (a 0)
    have hC : a 0 ≤ C 0 (N (a 0)) := hv.lower _
    have hh := ha 0
    rw [cuts,cuts,Nat.sub_zero]
    exact ⟨by omega,by omega,fun i hi => h _ i (Nat.lt_of_lt_of_le hi (hw _ _ (Nat.zero_le _)))⟩
  | succ k =>
    have hs' := hs k
    have he : a k < a (k+1) := by omega
    have hN := hu.strict he
    change N (a k) < N (a (k+1)) ∧ _
    refine ⟨hN,?_,?_⟩
    · have hC : C 0 (N (a k)) + a (k+1) ≤ C 0 (N (a (k+1))) + a k :=
        hv.distance (Nat.le_of_lt he)
      rw [hc _ _ (Nat.le_of_lt hN)] at hC
      change B (k+1) < C (N (a k)) (N (a (k+1))-N (a k))
      omega
    · intro i hi
      have hi' : k+1 ≤ a k := by have := ha k;omega
      have hl₀ := h (a k) i (Nat.lt_of_lt_of_le hi (hw _ _ hi'))
      have hl₁ := h (a (k+1)) i (Nat.lt_of_lt_of_le hi (hw _ _ (Nat.le_trans hi' (Nat.le_of_lt he))))
      have hh := hd k i hi
      unfold d at hh
      rw [hl i _ _ (Nat.le_of_lt hN),hr i _ _ (Nat.le_of_lt hN)] at hh hl₁
      change L i (N (a k)) (N (a (k+1))-N (a k)) ≤ R i (N (a k)) (N (a (k+1))-N (a k))
      omega

end
end LangtonsAnt.RangePower.Patch
