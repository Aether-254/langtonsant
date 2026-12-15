import Wide136Sight

/-!
# Charging a strip to a larger horizon

The true accounts share the same shortfall δ. Moving the unexposed seam
changes clocks but never the four port cardinalities, so we may use
different cuts for the two prefixes.
-/
namespace LangtonsAnt.RankPorts.Wide136Sight
open WideWord

def gap (w : WideWord) := 34 - w.P / 4

theorem charge_eq (w : WideWord) (hH : w.horizon = horizon) (s p : Bool) :
    money w.P s p + gap w = account s p := by
  have hp := w.limit
  rw [hH] at hp
  change w.P ≤ 136 at hp
  have hm := w.period
  have hz := w.pos
  cases s <;> cases p <;> simp [money, account, gap] <;> omega

theorem mass_total (w : WideWord) (hH : w.horizon = horizon) (s : Bool) :
    w.mass s w.span ≤ 68 := by
  have he := charge_eq w hH s false
  have ho := charge_eq w hH s true
  rw [mass, w.cost_total, w.cost_total]
  cases s <;> simp [account] at he ho <;> omega

theorem short_side (w : WideWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span) :
    ∃ s, w.mass s 7 ≤ quota s := by
  have he := w.cost_split true (d := 7) (n := w.span-7) (by omega) true
  have ho := w.cost_split true (d := 7) (n := w.span-7) (by omega) false
  have hx := w.mass_gap false (d := 7) (n := w.span-7) (by omega) (by omega)
  have ht := mass_total w hH true
  rw [mass, w.cost_total, w.cost_total] at ht
  simp only [mass, Bool.not_true, Bool.not_false] at he ho hx
  by_cases h : w.mass true 7 ≤ 35
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    simp [mass, quota] at h ⊢
    omega

theorem shape_recut (w : WideWord) (f s : Bool) (d k : Nat) (hk : k < w.P) :
    shape ((WideBand.recut w k hk).face f s d) = shape (w.face f s d) := by
  rw [face, face, WideRelabel.shape_rel, WideRelabel.shape_rel, WideBand.shape_recut]

def Cover : Prop :=
  ∀ (w : WideWord), w.horizon = horizon → 14 ≤ w.span →
    ∀ (f s : Bool) (d : Nat), d ≤ w.span → w.mass s d ≤ 21 →
    d ≤ 6 ∧ marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.face f s d)) = true

theorem Cover.partner_ok (ha : Cover) (w : WideWord)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (f s : Bool) {d : Nat} (hd : d ≤ w.span) :
    partner s d (account s false - w.cost s d false) (account s true - w.cost s d true)
      (shape (w.face f s d)) = true := by
  let n := w.span - d
  have he : d + n = w.span := by unfold n; omega
  have h₁ := w.cost_split s he true
  have h₂ := w.cost_split s he false
  have h₃ := charge_eq w hH s true
  have h₄ := charge_eq w hH s false
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn, hh⟩ := ha w hH hw f (!s) n (by omega) (by unfold mass; omega)
    rw [ite_eq_right (by omega : ¬ d < 8)]
    have ho : odd d = odd n := by
      have := w.span_even
      by_cases hp : d % 2 = 1
      · simp [odd, hp, show n%2 = 1 by omega]
      · simp [odd, hp, show n%2 ≠ 1 by omega]
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f (!s) n) = y := of_decide_eq_true hxy
    subst y
    apply List.any_eq_true.mpr
    refine ⟨gap w, List.mem_range.mpr (by omega), List.any_eq_true.mpr
      ⟨n, List.mem_range.mpr (by omega), ?_⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [show account s true - w.cost s d true - gap w = w.cost (!s) n false by omega,
      show account s false - w.cost s d false - gap w = w.cost (!s) n true by omega]
    refine ⟨⟨by omega, ho⟩, List.any_eq_true.mpr ⟨_, hy, ?_⟩⟩
    rw [← w.face_opposite f s he, w.face_eq]
    exact compatible_ok (w.view_legal f s d)

end LangtonsAnt.RankPorts.Wide136Sight
