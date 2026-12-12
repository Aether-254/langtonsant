import LocalRectangle

/-!
# Finite-data consequences: a completely visible six-column pattern

No whiteness outside the tested rectangle is needed here. We may
temporarily replace all columns from Y onward by white: just until the
first arrival there, this does not affect the ant's motion or the board
strictly west of Y. A seed found on that replacement necessarily has
its complete six-column signature strictly before the right edge.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Local
open EastExcursionReplay
open WidthTen (ClearBand RectangleGuard AtSeed seedBits)

variable {s : State} {X Y B : Int} {N : Nat}

/-- A genuinely finite set of cells. Column Y is not inspected. -/
def FreshBox (s : State) (X Y B : Int) : Prop :=
  ∀ p : Point, X ≤ p.1 → p.1 < Y → B ≤ weight p → weight p ≤ B+11 →
    s.board p = false

def clip (Y : Int) (s : State) : State :=
  { s with board := fun p => if p.1 < Y then s.board p else false }

theorem clip_step (hx : s.pos.1 < Y) : step (clip Y s) = clip Y (step s) := by
  simp only [clip,step,hx,↓reduceIte]
  congr 1
  funext p
  by_cases he : p = s.pos
  · subst p; simp [flip,hx]
  · simp [flip,he]

theorem clip_run (h : ∀ i, i < N → (run s i).pos.1 < Y) :
    run (clip Y s) N = clip Y (run s N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,run_succ,ih (fun i hi => h i (by omega)),clip_step (h n (by omega))]

/-- Reduce to an initially white infinite band without changing any
observable prefix ending at the first arrival in Y. -/
theorem reduce_box (hb : FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) :
    ClearBand (clip Y s) X B (B+11) ∧ ∃ t, t ≤ N ∧
      RectangleGuard (clip Y s) X Y B (B+11) t ∧ Y ≤ (run (clip Y s) t).pos.1 ∧
      ∀ j, j ≤ t → run (clip Y s) j = clip Y (run s j) := by
  obtain ⟨t,ht,hx,hmin⟩ := least_witness (fun t => East Y (run s t)) N he
  have same (j : Nat) (hj : j ≤ t) : run (clip Y s) j = clip Y (run s j) :=
    clip_run fun i hi => Int.lt_of_not_ge (hmin i (by omega))
  refine ⟨?_,t,ht,?_,?_,same⟩
  · intro p hX hl hu
    simp only [clip]
    split
    · exact hb _ hX (by assumption) hl hu
    · rfl
  · intro j hj
    rw [same j hj]
    exact hg j (by omega)
  · rw [same t (by omega)]
    exact hx

/-- Includes the complete bitmap and the white margin up to Y, but
makes no claim about the board at or beyond Y. -/
def Pattern (Y B : Int) (u : State) : Prop :=
  u.pos.1+5 < Y ∧ weight u.pos = B+2 ∧ u.dir = .east ∧
  ∀ p : Point, u.pos.1 ≤ p.1 → p.1 < Y → B ≤ weight p → weight p ≤ B+10 →
    u.board p = seedBits.testBit (11*(p.1-u.pos.1).toNat + (weight p-B).toNat)

theorem pattern_iff : Pattern Y B s ↔ AtSeed B (clip Y s) := by
  constructor
  · rintro ⟨h5,hs,hd,hm⟩
    refine ⟨hs,hd,?_⟩
    intro p hx hlo hhi
    change s.pos.1 ≤ p.1 at hx
    simp only [clip]
    by_cases hy : p.1 < Y
    · rw [ite_eq_left hy]
      exact hm _ hx hy hlo hhi
    · rw [ite_eq_right hy]
      symm
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (show seedBits < 2^66 by decide +kernel)
        (Nat.pow_le_pow_right (by decide) (by omega))
  · rintro ⟨hw,hd,hm⟩
    refine ⟨?_,hw,hd,?_⟩
    · let p : Point := (s.pos.1+5,B+10-(s.pos.1+5))
      have hp : p.1 = s.pos.1+5 := rfl
      have hw : weight p = B+10 := by dsimp [p,weight]; omega
      have h := hm p (show s.pos.1 ≤ p.1 by omega) (by omega) (by omega)
      simp only [clip,hp,hw,show s.pos.1+5-s.pos.1 = 5 by omega,
        show B+10-B = 10 by omega] at h
      have hbit : seedBits.testBit (11*(5:Int).toNat + (10:Int).toNat) = true := by
        decide +kernel
      rw [hbit] at h
      split at h
      · assumption
      · contradiction
    · intro p hx hy hlo hhi
      simpa only [clip,hy,↓reduceIte] using hm p hx hlo hhi

theorem box_delay (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) :
    2*(Y-s.pos.1) + 32*((Y-X-17).toNat : Int) ≤ (N:Int)+1 := by
  obtain ⟨hb',t,ht,hg',he',_⟩ := reduce_box hb hg he
  have h := rectangle_delay (s:=clip Y s) hw hxy hb' hg' he'
  simp only [clip] at h
  omega

theorem box_rate (hw : s.pos.1 < X)
    (hb : FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) : 34*(Y-X) ≤ (N:Int)+543 := by
  obtain ⟨hb',t,ht,hg',he',_⟩ := reduce_box hb hg he
  have := rectangle_rate (s:=clip Y s) hw hb' hg' he'
  omega

/-- A sufficiently fast crossing exhibits a fully visible pattern
*before* the crossing. Only the finite box needs to be initially white. -/
theorem box_trigger (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+1 < 2*(Y-s.pos.1) + 32*((Y-X-17).toNat : Int) +
        8*((Y-X-23).toNat : Int)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j < N ∧ X+11 ≤ (run s j).pos.1 ∧
      Pattern Y D (run s j) := by
  obtain ⟨hb',t,ht,hg',he',same⟩ := reduce_box hb hg he
  obtain ⟨D,j,hD,hj,hx,hp⟩ := rectangle_trigger (s:=clip Y s) hw hxy hb' hg' he'
    (by change (t:Int)+1 < 2*(Y-s.pos.1) + _ + _; omega)
  rw [same j hj] at hx hp
  have hm := pattern_iff.mpr hp
  have hj' : j < t := by
    by_cases hj' : j=t
    · subst j
      rw [same t (by omega)] at he'
      change Y ≤ (run s t).pos.1 at he'
      have := hm.1
      omega
    · omega
  exact ⟨D,j,hD,by omega,hx,hm⟩

theorem box_pattern (hw : s.pos.1 < X)
    (hb : FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+727 < 42*(Y-X)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j < N ∧ X+11 ≤ (run s j).pos.1 ∧
      Pattern Y D (run s j) :=
  box_trigger hw (by omega) hb hg he (by omega)

/-- The clear exterior is needed only to infer an infinite standard tail
from the finite pattern. -/
theorem pattern_standard (h : Pattern Y B s) (hw : ClearBand s Y B (B+10)) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨hy,hd,hm⟩ := pattern_iff.mp h
  apply WidthTen.canonical_seed (X:=s.pos.1) (B:=B) rfl hy hd
  intro p hx hlo hhi
  have := hm p hx hlo hhi
  by_cases hY : p.1 < Y
  · simpa only [clip,hY,↓reduceIte,seedBits] using this
  · rw [hw p (by omega) hlo hhi]
    simpa only [clip,hY,↓reduceIte,seedBits] using this

#print axioms pattern_iff
#print axioms box_delay
#print axioms box_rate
#print axioms box_trigger
#print axioms box_pattern
#print axioms pattern_standard

end LangtonsAnt.WhiteBarrier.RecordDelay.Local
