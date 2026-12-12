import RecordPlacement
import GapCombined

namespace LangtonsAnt.Oblique.Record
open WidthTen Tilt DiagonalStrip

variable {s : State} {a b W T k : Nat} {L : Int} {D : Row → Prop}

def Price (a b W : Nat) : Prop :=
  let c := b-a
  16*b ≤ W+22*c+Nat.gcd (2*b) c+(2*b-12*c)

theorem east_price (hro : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (ht : Tube s 0 a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  let c := b-a
  have heq (p : Point) : (b:Int)*weight p-c*p.1 = linear a b p := by
    have hc : (c:Int) = (b:Int)-a := by unfold c;omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have ht' (t : Nat) : L ≤ (b:Int)*weight (run s t).pos-c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos-c*(run s t).pos.1 ≤ L+W := by
    rw [heq]
    exact ht t (Nat.zero_le _)
  have hh := east hro htm hs (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal ht ha (by omega) (by omega)) ht'
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hh
  change 16*b ≤ W+22*c+Nat.gcd (2*b) c+(2*b-12*c)
  unfold surcharge at hh
  omega

theorem price (hro : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Price a b W := by
  have ht : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha (by omega)).escapes with he | hw
  · exact east_price hro htm hs ht ha hab hf' he
  · apply east_price hro htm hs (half_tube ht) ha hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem combined (hab : a < b) (hw : Wall.Price a b W) (hg : Gap.Price a b W)
    (hr : Price a b W) :
    130*a ≤ 9*W ∧ (5*(b-a) ≤ a → 160*a ≤ 11*W) ∧
    (9*W ≤ 130*a → ∃ m : Nat, a=9*m ∧ b=11*m ∧ W=130*m) := by
  have hc := Nat.gcd_le_right (2*b) (by omega : 0 < b-a)
  have h := (hw.linear (by omega)).1
  have h' := hg.inward (by omega)
  rw [ite_eq_left hab] at h'
  unfold delta at h h'
  unfold Price at hr
  dsimp only at hr
  refine ⟨by omega,by omega,fun _ => ⟨a/9,by omega,by omega,by omega⟩⟩

end LangtonsAnt.Oblique.Record
