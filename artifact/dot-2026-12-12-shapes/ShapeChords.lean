import ShapeStandard

/-! Exact decision for a bound on axis-aligned chord lengths. -/

namespace LangtonsAnt.Oblique.Test

variable {s : State} {D : Nat}

theorem offset_pos {x m : Int} {k : Nat} (hx : x.natAbs < k) (hm : 0 < m) :
    0 < x + (k:Int)*m := by
  have hh := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (Int.natCast_nonneg k)
  rw [Int.mul_one] at hh
  omega

theorem offset_neg {x m : Int} {k : Nat} (hx : x.natAbs < k) (hm : m < 0) :
    x + (k:Int)*m < 0 := by
  have hh := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ -1) (Int.natCast_nonneg k)
  rw [Int.mul_neg, Int.mul_one] at hh
  omega

theorem offset_ne {x m : Int} {k : Nat} (hx : x.natAbs < k) (hm : m ≠ 0) :
    x + (k:Int)*m ≠ 0 := by
  by_cases hp : 0 < m
  · exact Int.ne_of_gt (offset_pos hx hp)
  · exact Int.ne_of_lt (offset_neg hx (by omega))

def chords (D : Nat) : Shape where
  pair p := decide ((p.1 = 0 → p.2.natAbs ≤ D) ∧ (p.2 = 0 → p.1.natAbs ≤ D))
  allowed v := decide (v.1 ≠ 0 ∧ v.2 ≠ 0)
  symmetric p := by simp [negPoint]
  far z v k hx hy hv _ := by
    obtain ⟨hm,hn⟩ := of_decide_eq_true hv
    exact decide_eq_true ⟨fun he => (offset_ne hx hm he).elim,
      fun he => (offset_ne hy hn he).elim⟩

theorem fits_chords : Fits (chords D) s ↔ Chords s D := by
  simp only [Fits, chords, delta, subPoint, decide_eq_true_eq, Chords, x, y]
  constructor
  · intro h
    constructor
    · intro i j he
      have := (h i j).1 (by omega)
      omega
    · intro i j he
      have := (h i j).2 (by omega)
      omega
  · rintro ⟨hx,hy⟩ i j
    constructor
    · intro he
      have ha := hx i j (by omega)
      have hb := hx j i (by omega)
      omega
    · intro he
      have ha := hy i j (by omega)
      have hb := hy j i (by omega)
      omega

def chordCap (D : Nat) := periodCap 0 (chordWidth D)

theorem pump_chords (D : Nat) : canPump (chords D) (chordCap D) := by
  intro s hf h
  obtain ⟨t,P,m,n,hp,hm,hn,hb,hh,_⟩ := (fits_chords.mp h).effective hf
  exact ⟨t,P,(m,n),hp,hb,hh,decide_eq_true ⟨hm,hn⟩⟩

theorem chords_classify_iff (D : Nat) :
    classify (chords D) (chordCap D) = true ↔
    ∀ s : State, FiniteSupport s.board → Chords s D → EventuallyStandard s := by
  simp only [classify_iff (pump_chords D), fits_chords]

theorem chords_suffix_iff (D : Nat) :
    classify (chords D) (chordCap D) = true ↔
    ∀ s : State, FiniteSupport s.board → (∃ T, Chords (run s T) D) → EventuallyStandard s := by
  simp only [classify_suffix_iff (pump_chords D), fits_chords]

/-- Countably many *finite* checks exactly cover classification of
all non-axial translating tails. This theorem does not assert their
success and does not decide whether an arbitrary seed translates. -/
theorem all_chords_iff :
    (∀ D, classify (chords D) (chordCap D) = true) ↔
    ∀ s : State, FiniteSupport s.board → NonAxialTail s → EventuallyStandard s := by
  constructor
  · intro h s hf hn
    obtain ⟨D,hd⟩ := (chords_iff hf).mpr hn
    exact (chords_classify_iff D).mp (h D) s hf hd
  · intro h D
    exact (chords_classify_iff D).mpr (fun s hf hs => h s hf ((chords_iff hf).mp ⟨D,hs⟩))

end LangtonsAnt.Oblique.Test
