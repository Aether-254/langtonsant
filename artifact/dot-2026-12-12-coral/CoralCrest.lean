import CoralCertified
import GulfCertified

/-!
# The three-lane consequence of the six-unit ledger

The nine lower cuts cost at least 30 and the seven upper cuts at
least 36. The general ledger loses at most four units in between.
Since the span is even and the period is 2 mod 4, one of those
four units is necessarily recovered after rounding.
-/
namespace LangtonsAnt.RankPorts.Vault
open OddTransit

variable {P : Nat} {r : Nat → Bool}

theorem coral_interior (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 16 ≤ layerWidth P r) : 6*layerWidth P r + 30 ≤ (P:Int) := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true 7 (by omega)
  have ha := lower_nine w.ok w.drift (by omega)
  have hc := top_seven w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=7) (n:=w.span-7) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hm := period_ledger w.ok w.zero
  have hn := wake_parity w.ok w.zero
  rw [w.drift] at hn
  have hx := OddTransit.Coral.splice w.ok w.zero (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-7) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=36) (by omega)
  omega

theorem coral_width (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    4*layerWidth P r + 70 ≤ (P:Int) ∧ 11*layerWidth P r + 76 ≤ 2*(P:Int) ∧
      6*layerWidth P r + 30 ≤ (P:Int) := by
  obtain ⟨hp,hq⟩ := gulf_width h hd
  refine ⟨hp,hq,?_⟩
  by_cases hw : 16 ≤ layerWidth P r
  · exact coral_interior h hd hw
  · omega

theorem coral_signed (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : (wordDrift P r).1.natAbs=3) :
    6*layerWidth P r + 30 ≤ (P:Int) := by
  obtain ⟨w,hw,hd,he⟩ := DiagonalFrame.normalize h hz
  rw [hk] at hd
  rw [← he]
  exact (coral_width hw hd).2.2

variable {s : State} {T : Nat} {v : Point}

theorem coral_physical (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      4*W+70 ≤ (P:Int) ∧ 11*W+76 ≤ 2*(P:Int) ∧
      6*W+30 ≤ (P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h
    (DiagonalFrame.positive h (by omega)) (by decide : 0<3) hx hy
  exact ⟨_,he,(clocks hc hd).2,coral_width hc hd⟩

theorem coral_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    6*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +30 ≤ (P:Int) := by
  obtain ⟨_,hw,_,_,_,hp⟩ := coral_physical hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.Vault
