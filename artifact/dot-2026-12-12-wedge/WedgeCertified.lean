import WedgePrice
import WedgeResidues
import CrownCertified
import WedgeFinal

namespace LangtonsAnt.Oblique

theorem Wedge.checked : Wedge.Corner.Safe (Classical.choose Wedge.Corner.certified) :=
  Classical.choose_spec Wedge.Corner.certified

variable {s : State} {a b W T : Nat} {B : Int}

theorem Wedge.rim_counts {m : Int} {P S : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ 17*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ 18*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length :=
  Wedge.periodic_counts Wedge.checked hf hm hp hh hs hn

theorem Tube.wedge_price
    (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Wedge.Price a b W :=
  Wedge.price Wedge.checked h hb hab hf

theorem Tube.steep_wedge
    (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) :
    218*b ≤ 15*W ∧ (15*W ≤ 218*b → ∃ m : Nat, a=17*m ∧ b=15*m ∧ W=218*m) :=
  Wedge.combined hab (h.first_exit_price hb hab hf) (h.wedge_price hb hab hf)

theorem Tube.wedge_equality
    (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) (hw : 2*W ≤ 29*min a b) :
    ∃ m : Nat, a=4*m ∧ b=5*m ∧ W=58*m := by
  by_cases hh : a < b
  · exact (h.shallow_crown ha hh hf).2.2 (by omega)
  · have := (h.steep_wedge hb (by omega) hf).1
    omega

theorem Test.classify_below_wedge
    (hb : 0 < b) (hab : b < a) (hw : 15*W < 218*b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff (by omega : 0 < a) hb W).mpr
  rintro s hf ⟨T,B,h⟩
  have := (h.steep_wedge hb hab hf).1
  omega

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_steep_wedge
    {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (hab : b < a) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    218*b ≤ 15*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    (ht.steep_wedge hb hab (wordRealization_finite P w)).1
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
