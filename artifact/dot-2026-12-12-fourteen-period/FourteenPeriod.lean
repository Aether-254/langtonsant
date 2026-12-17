import UnitDiagonalExtremal
import PeriodicWordRealization
import HighwayEntrance
import ReadTail

/-!
# Consistent words with small transverse span

The finite realization starts after 2P full prescribed cycles; its
translated origin does not affect the sum coordinate when the drift
has zero weight. The capture rule below is supplied separately so
the word calculation does not import numerical table data.
-/

namespace LangtonsAnt.Fourteen.Period

variable {P : Nat} {w : Nat → Bool}

def Sound : Prop := ∀ {s : State}, FiniteSupport s.board → ∀ B : Int,
  (∀ n : Nat, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+15) →
  EventuallyStandard s

/-- The exact phase layer is retained, even for negative first-coordinate drift. -/
theorem realization_layer (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (n : Nat) : weight (run (wordRealization P w) n).pos = layer (wordPos w (n%P)) := by
  have hp : 0 < P := by
    rcases Nat.eq_zero_or_pos P with rfl | hp
    · exact False.elim (h.2.1 rfl)
    · exact hp
  rw [h.realization_run hp]
  change weight (wordPos (repeatWord P w) (P*(2*P)+n)) = _
  rw [repeatWord_position h.1]
  have hm : (P*(2*P)+n)%P = n%P := by
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  rw [hm, show wordPos (repeatWord P w) (n%P) = wordPos w (n%P) from
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt (Nat.mod_lt n hp)))]
  have hs := congrArg (fun x : Int => (((P*(2*P)+n)/P : Nat) : Int) * x) hd
  simp only [weight, Int.mul_add, Int.mul_zero] at hs
  simp only [layer, weight, addPoint, scalePoint]
  omega

theorem realization_band (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (hw : layerWidth P w ≤ 15) (n : Nat) :
    botLayer P w ≤ weight (run (wordRealization P w) n).pos ∧
    weight (run (wordRealization P w) n).pos ≤ botLayer P w + 15 := by
  have hp : 0 < P := by
    rcases Nat.eq_zero_or_pos P with rfl | hp
    · exact False.elim (h.2.1 rfl)
    · exact hp
  rw [realization_layer h hd n]
  have hn := Nat.mod_lt n hp
  have hi := layer_le_topLayer (w:=w) hn
  unfold layerWidth at hw
  exact ⟨botLayer_le_layer hn, by omega⟩

/-- A strip soundness proof forces standardness of the canonical realization. -/
theorem standard (a : Sound) (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (hw : layerWidth P w ≤ 15) : EventuallyStandard (wordRealization P w) :=
  a (wordRealization_finite P w) (botLayer P w) (realization_band h hd hw)

theorem divides (a : Sound) (h : ConsistentWord P w) (hd : weight (wordDrift P w) = 0)
    (hw : layerWidth P w ≤ 15) : 104 ∣ P := by
  have hp : 0 < P := by
    rcases Nat.eq_zero_or_pos P with rfl | hp
    · exact False.elim (h.2.1 rfl)
    · exact hp
  obtain ⟨T,v,hv,hs⟩ := standard a h hd hw
  exact hs.1.period_dvd_of_diagonal104 hv (h.realization_highway hp)

theorem wide (a : Sound) (hn : ¬104 ∣ P) (h : ConsistentWord P w)
    (hd : weight (wordDrift P w) = 0) : 16 ≤ layerWidth P w := by
  apply Classical.byContradiction
  intro hw
  exact hn (divides a h hd (by omega))

theorem sixteen_144 (a : Sound) (h : ConsistentWord 144 w)
    (hd : wordDrift 144 w = (2,-2)) : 16 ≤ layerWidth 144 w :=
  wide a (by decide) h (by rw [hd]; rfl)

#print axioms realization_layer
#print axioms realization_band
#print axioms standard
#print axioms divides
#print axioms wide
#print axioms sixteen_144
end LangtonsAnt.Fourteen.Period
