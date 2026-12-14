import Crest138Limits
import DiagonalCapture

/-! Complete reduction of the exact three-cell diagonal case at period 138
to the two remaining exact strip widths. The leaf checks are premises. -/
namespace LangtonsAnt.MidPeriod.Crest138
open RankPorts

def MissingWidth (W : Int) : Prop :=
  ∀ {r : Nat→Bool}, ConsistentWord 138 r → wordDrift 138 r=(3,-3) →
    layerWidth 138 r≠W

theorem narrow (h14 : MissingWidth 14) (h16 : MissingWidth 16) :
    DriftSpanBound 138 3 := by
  intro r hc hd
  have ht := (Vault.width_at_most hc hd (by decide)).2 (by decide)
  have hNonneg : 0≤layerWidth 138 r := by
    have h := botLayer_le_topLayer (w:=r) hc.pos_period
    unfold layerWidth
    omega
  obtain ⟨w,hp,hr,_,_⟩ := Vault.choose hc hd false 0 hNonneg
  have hspan := w.span_cast
  have he := w.span_even
  have hh : (w.span : Int) = layerWidth 138 r := by
    simpa only [hp,hr,layerWidth] using hspan
  have hpar : layerWidth 138 r%2=0 := by
    rw [← hh]
    omega
  have a := h14 hc hd
  have b := h16 hc hd
  omega

theorem no_physical (h14 : MissingWidth 14) (h16 : MissingWidth 16)
    {s : State} {T : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) (h : HighwayFrom s T 138 v) : False := by
  have hx' : v.1=3 ∨ v.1= -3 :=
    Int.natAbs_eq_natAbs_iff.mp (show v.1.natAbs=(3 : Int).natAbs from hx)
  have hy' : v.2=3 ∨ v.2= -3 :=
    Int.natAbs_eq_natAbs_iff.mp (show v.2.natAbs=(3 : Int).natAbs from hy)
  have hs := diagonal_captured (narrow h14 h16) (by decide) (by decide) ⟨hx',hy'⟩ hf h
  obtain ⟨U,w,hw,hU⟩ := hs
  have hdiv := hU.1.period_dvd_of_diagonal104 hw h
  omega

theorem no_word (h14 : MissingWidth 14) (h16 : MissingWidth 16)
    {r : Nat→Bool} (h : ConsistentWord 138 r) (hd : wordDrift 138 r=(3,-3)) : False := by
  obtain ⟨s,hf,ht,_⟩ := h.realizable h.period_pos
  apply no_physical h14 h16 hf _ _ ht
  · rw [hd]; decide
  · rw [hd]; decide

#print axioms narrow
#print axioms no_physical
#print axioms no_word
end LangtonsAnt.MidPeriod.Crest138
