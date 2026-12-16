import RidgePreflight
import BastionCertified
import RidgeFinal

namespace LangtonsAnt.Oblique

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.ridge_price (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Ridge.Price a b W :=
  Ridge.price Ridge.Data.certified h hb hab hf

theorem Tube.steep_ridge (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    44*b ≤ 3*W ∧ (3*W ≤ 44*b → ∃ m : Nat, a=17*m ∧ b=15*m ∧ W=220*m) :=
  Ridge.combined hab (h.bastion_price hb hab hf) (h.ridge_price hb hab hf)

theorem Tube.ridge_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 44*min a b ≤ 3*W := by
  by_cases hab : a < b
  · have := (h.shallow_pinnacle ha hab hf).1
    omega
  · have := (h.steep_ridge hb (by omega) hf).1
    omega

theorem Tube.ridge_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 3*W ≤ 44*min a b) :
    (∃ m : Nat, a=6*m ∧ b=7*m ∧ W=88*m) ∨
    (∃ m : Nat, a=9*m ∧ b=11*m ∧ W=132*m) ∨
    (∃ m : Nat, a=17*m ∧ b=15*m ∧ W=220*m) := by
  by_cases hab : a < b
  · rcases (h.shallow_pinnacle ha hab hf).2 (by omega) with h₁ | h₂
    · exact .inl h₁
    · exact .inr (.inl h₂)
  · exact .inr (.inr ((h.steep_ridge hb (by omega) hf).2 (by omega)))

/-- Just below 103/7 every normalized tube can be rescaled into one
of three explicit tubes attaining the 44/3 lower bound. -/
theorem Tube.ridge_rays (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 7*W < 103*min a b) :
    (∃ m : Nat, 0 < m ∧ a=6*m ∧ b=7*m ∧ 88*m ≤ W ∧ W < 89*m ∧
      Tube s T 6 7 ((B+W)/m-88) 88) ∨
    (∃ m : Nat, 0 < m ∧ a=9*m ∧ b=11*m ∧ 132*m ≤ W ∧ W < 133*m ∧
      Tube s T 9 11 ((B+W)/m-132) 132) ∨
    (∃ m : Nat, 0 < m ∧ a=17*m ∧ b=15*m ∧ 220*m ≤ W ∧ W < 221*m ∧
      Tube s T 17 15 ((B+W)/m-220) 220) := by
  by_cases hab : a < b
  · rcases Ridge.shallow hab (h.pinnacle_price ha hab hf) (h.gap_price ha hb hn hf)
        (h.crown_price ha hab hf) (by omega) with ⟨m,h1,h2,h3,h4⟩ | ⟨m,h1,h2,h3,h4⟩
    · have hm : 0 < m := by omega
      refine .inl ⟨m,hm,h1,h2,h3,h4,?_⟩
      rw [h1,h2] at h
      exact h.unscale hm h4
    · have hm : 0 < m := by omega
      refine .inr (.inl ⟨m,hm,h1,h2,h3,h4,?_⟩)
      rw [h1,h2] at h
      exact h.unscale hm h4
  · have hba : b < a := by omega
    obtain ⟨m,h1,h2,h3,h4⟩ := Ridge.steep hba (h.bastion_price hb hba hf)
        (h.ridge_price hb hba hf) (by omega)
    have hm : 0 < m := by omega
    refine .inr (.inr ⟨m,hm,h1,h2,h3,h4,?_⟩)
    rw [h1,h2] at h
    exact h.unscale hm h4

theorem Tube.collapse_ridge (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 3*W < 44*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.ridge_gap ha hb hn hf
  omega

theorem Test.classify_below_ridge (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 3*W < 44*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_ridge ha hb hf hw)).elim

/-- The sole survivor of the previous Bastion reduction cannot occur. -/
theorem Test.primitive_nine_eight :
    Test.classify (Test.tube 9 8 117) (Test.tubeCap 9 8 117) = true :=
  Test.classify_below_ridge (by decide) (by decide) (by decide) (by decide)

/-- No evaluation of these classifiers is assumed. Their conjunction
is equivalent to the proposed next width bound. -/
theorem Test.ridge_threshold_iff :
    (Test.classify (Test.tube 6 7 88) (Test.tubeCap 6 7 88) = true ∧
     Test.classify (Test.tube 9 11 132) (Test.tubeCap 9 11 132) = true ∧
     Test.classify (Test.tube 17 15 220) (Test.tubeCap 17 15 220) = true) ↔
    ∀ {s : State} {a b W T : Nat} {B : Int}, 0 < a → 0 < b → a ≠ b →
      FiniteSupport s.board → Tube s T a b B W → 103*min a b ≤ 7*W := by
  rw [Test.tube_classify_iff (by decide : 0 < 6) (by decide : 0 < 7),
    Test.tube_classify_iff (by decide : 0 < 9) (by decide : 0 < 11),
    Test.tube_classify_iff (by decide : 0 < 17) (by decide : 0 < 15)]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ s a b W T B ha hb hn hf h
    by_cases hw : 7*W < 103*min a b
    · have hbad := Test.not_standard_of_unequal h ha hb hn
      rcases h.ridge_rays ha hb hn hf hw with
        ⟨m,_,_,_,_,_,hz⟩ | ⟨m,_,_,_,_,_,hz⟩ | ⟨m,_,_,_,_,_,hz⟩
      · exact (hbad (h₁ s hf ⟨T,_,hz⟩)).elim
      · exact (hbad (h₂ s hf ⟨T,_,hz⟩)).elim
      · exact (hbad (h₃ s hf ⟨T,_,hz⟩)).elim
    · omega
  · intro hu
    refine ⟨?_,?_,?_⟩ <;> rintro s hf ⟨T,B,h⟩ <;>
      have hbad := hu (by decide) (by decide) (by decide) hf h <;> omega

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_ridge_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    44*min a b ≤ 3*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.ridge_gap ha hb hn (wordRealization_finite P w)
  intro t _
  rw [hc.realization_run hp]
  let i := P*(2*P)+t
  change B ≤ linear a b (wordPos (repeatWord P w) i) ∧
    linear a b (wordPos (repeatWord P w) i) ≤ B + W
  have hi := Nat.mod_lt i hp
  have hf : wordPos (repeatWord P w) (i%P) = wordPos w (i%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_position hc.1 i,hf]
  have he := Test.linear_offset a b (wordPos w (i%P)) (wordDrift P w) (i/P)
  rw [hv,Int.mul_zero,Int.add_zero] at he
  rw [show addPoint (wordPos w (i%P)) (scalePoint (wordDrift P w) (i/P : Nat)) =
    Test.offset (wordPos w (i%P)) (wordDrift P w) (i/P) by rfl,he]
  exact hs _ hi

end LangtonsAnt.Oblique
