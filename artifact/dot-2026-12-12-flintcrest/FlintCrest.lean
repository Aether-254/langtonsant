import FlintMass
import VaultCrest

/-!
# Keeping the three-cell wall overhead across large widths

The nine lower cuts cost at least 30 and the seven upper cuts cost at
least 36. Between them the odd rows satisfy the directional charge
bound, with at most two unpaid units per end of the intervening gap.
-/
namespace LangtonsAnt.RankPorts.Vault
open OddTransit

theorem Word.incidence (w : Word) : Flint.Incidence w.P w.read (w.mass false) := by
  intro k hk hw
  have h := w.cross_pair false hk (by unfold Word.span;omega)
  change w.cross false (k-1) + w.cross false k =
    OddTransit.Wall.visits w.P w.read (botLayer w.P w.read+k) at h
  rw [w.mass_step,← h,← Nat.add_assoc,← w.mass_step false (k-1),Nat.sub_add_cancel hk]

variable {P : Nat} {r : Nat → Bool}

theorem lower_nine (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 9 ≤ layerWidth P r) : 30 ≤ charge P r false 9 := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd false 9 hw
  have hm := bottom_eight w.ok w.drift (by omega)
  rw [← w.mass_charge] at hm ⊢
  have := w.mass_gap false (d:=8) (n:=9) (by decide) (by unfold Word.span;omega)
  omega

theorem crest_interior (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 16 ≤ layerWidth P r) : 14*layerWidth P r + 166 ≤ 3*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true 7 (by omega)
  have ha := lower_nine w.ok w.drift (by omega)
  have hc := top_seven w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=7) (n:=w.span-7) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hx := Flint.splice w.ok w.zero (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-7) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=36) (by omega)
  omega

theorem crest_width (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    4*layerWidth P r + 70 ≤ (P:Int) ∧ 14*layerWidth P r + 166 ≤ 3*(P:Int) := by
  have hp := period_width h hd
  refine ⟨hp,?_⟩
  by_cases hw : 16 ≤ layerWidth P r
  · exact crest_interior h hd hw
  · omega

variable {s : State} {T : Nat} {v : Point}

theorem crest_physical (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      4*W+70 ≤ (P:Int) ∧ 14*W+166 ≤ 3*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h
    (DiagonalFrame.positive h (by omega)) (by decide : 0<3) hx hy
  exact ⟨_,he,(clocks hc hd).2,crest_width hc hd⟩

theorem crest_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    14*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +166 ≤ 3*(P:Int) := by
  obtain ⟨_,hw,_,_,hp⟩ := crest_physical hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.Vault
