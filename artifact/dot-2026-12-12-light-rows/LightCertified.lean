import LightChecked
import LightWidth

/-!
# Public width estimates from the two-strand reduction
-/
namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int}

/-- At a minimal pair of interior odd rows, neither can send a white
    read toward the other. The positive-X convention is for this local
    theorem only. -/
theorem thin_pair (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t)
    (hu : t+2 < topLayer P r) (ho : t%2=1)
    (ha : (layerPhases P r t).length = 4)
    (hb : (layerPhases P r (t+2)).length = 4) :
    (∀ i ∈ layerPhases P r t, r i = false → beta r i = false) ∧
    (∀ i ∈ layerPhases P r (t+2), r i = false → beta r i = true) := by
  obtain ⟨lo⟩ := extract h hz hl (by omega) ho (by omega)
  obtain ⟨hi⟩ := extract h hz (t:=t+2) (by omega) hu (by omega) (by omega)
  let A : Band P r t := ⟨h,hz,ho,lo,hi⟩
  constructor
  · intro i hi hc
    cases he : beta r i with
    | false => rfl
    | true =>
      rcases lo.cover i hi with e|e|e|e
      · rw [e,lo.up_black] at hc; contradiction
      · rw [e,lo.down_black] at hc; contradiction
      · rw [e] at he; exact (A.no_return checked hk (x:=.a) (by decide) he).elim
      · rw [e] at he; exact (A.no_return checked hk (x:=.b) (by decide) he).elim
  · intro i hm hc
    cases he : beta r i with
    | true => rfl
    | false =>
      rcases hi.cover i hm with e|e|e|e
      · rw [e,hi.up_black] at hc; contradiction
      · rw [e,hi.down_black] at hc; contradiction
      · rw [e] at he; exact (A.no_return checked hk (x:=.d) (by decide) he).elim
      · rw [e] at he; exact (A.no_return checked hk (x:=.c) (by decide) he).elim

theorem thirteen (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t)
    (hu : t+4 < topLayer P r) (ho : t%2=1) :
    13 ≤ (layerPhases P r t).length + (layerPhases P r (t+2)).length +
      (layerPhases P r (t+4)).length :=
  triple checked h hz hk hl hu ho

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) ∧
      13*layerWidth P r ≤ 3*(P:Int)+10 := by
  have hp := price_of_scan checked h hz
  exact ⟨hp,linear_of_price (layerWidth_even_of_layer_zero h hz) hp⟩

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      13*W ≤ 3*(P:Int)+10 :=
  physical_of_scan checked hf h hx he

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    13*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      ≤ 3*(P:Int)+10 := by
  obtain ⟨_,hw,_,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Light
