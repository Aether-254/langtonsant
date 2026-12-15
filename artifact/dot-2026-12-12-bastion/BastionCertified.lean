import BastionPreflight
import PinnacleCertified
import BastionSouthFinal
import TripleWidth

namespace LangtonsAnt.Oblique

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.bastion_price (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Bastion.Price a b W :=
  Bastion.price (Wall.timed_of_chunks (by decide) Mirror.Verified.allChunks) Wall.South.safe
    Bastion.South.safe Mirror.Verified.checkedTable h hb hab hf

theorem Tube.steep_bastion (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    117*b ≤ 8*W ∧ (3*W < 44*b → ∃ m : Nat, a=9*m ∧ b=8*m ∧ 117*m ≤ W ∧ W < 118*m) :=
  h.bastion_of Bastion.South.safe hb hab hf

theorem Tube.bastion_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 117*min a b ≤ 8*W := by
  by_cases hab : a < b
  · have := (h.shallow_pinnacle ha hab hf).1
    omega
  · have := (h.steep_bastion hb (by omega) hf).1
    omega

theorem Tube.bastion_ray (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 3*W < 44*min a b) :
    ∃ m : Nat, 0 < m ∧ a=9*m ∧ b=8*m ∧ 117*m ≤ W ∧ W < 118*m ∧
      Tube s T 9 8 ((B+W)/m-117) 117 := by
  by_cases hab : a < b
  · have := (h.shallow_pinnacle ha hab hf).1
    omega
  obtain ⟨m,h1,h2,h3,h4⟩ := (h.steep_bastion hb (by omega) hf).2 (by omega)
  have hm : 0 < m := by omega
  refine ⟨m,hm,h1,h2,h3,h4,?_⟩
  rw [h1,h2] at h
  exact h.unscale hm h4

theorem Tube.bastion_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 8*W ≤ 117*min a b) :
    ∃ m : Nat, 0 < m ∧ a=9*m ∧ b=8*m ∧ W=117*m := by
  obtain ⟨m,hm,h1,h2,h3,_⟩ := h.bastion_ray ha hb hn hf (by omega)
  exact ⟨m,hm,h1,h2,by omega⟩

theorem Tube.collapse_bastion (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 8*W < 117*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.bastion_gap ha hb hn hf
  omega

theorem Test.classify_below_bastion (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 8*W < 117*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_bastion ha hb hf hw)).elim

/-- The entire strict interval below 44/3 has only one remaining
unscaled classifier. No computation of that classifier is assumed. -/
theorem Test.bastion_threshold_iff :
    Test.classify (Test.tube 9 8 117) (Test.tubeCap 9 8 117) = true ↔
    ∀ {s : State} {a b W T : Nat} {B : Int}, 0 < a → 0 < b → a ≠ b →
      FiniteSupport s.board → Tube s T a b B W → 44*min a b ≤ 3*W := by
  rw [Test.tube_classify_iff (by decide : 0 < 9) (by decide : 0 < 8)]
  constructor
  · intro ht s a b W T B ha hb hn hf h
    by_cases hw : 3*W < 44*min a b
    · obtain ⟨m,_,_,_,_,_,hz⟩ := h.bastion_ray ha hb hn hf hw
      exact (Test.not_standard_of_unequal h ha hb hn (ht s hf ⟨T,_,hz⟩)).elim
    · omega
  · rintro hu s hf ⟨T,B,h⟩
    have hbad := hu (by decide) (by decide) (by decide) hf h
    omega

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_bastion_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    117*min a b ≤ 8*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.bastion_gap ha hb hn (wordRealization_finite P w)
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
