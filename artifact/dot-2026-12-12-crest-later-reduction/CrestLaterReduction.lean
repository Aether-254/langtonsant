import Crest142Terminal
import Crest146Near
import Crest138Width16Verified
import DiagonalCapture

/-! Through 146 the only wider three-cell diagonal candidates have
width 14 or 16. Both late width-16 checks are expressed as hypotheses. -/
namespace LangtonsAnt.MidPeriod.CrestLater
open RankPorts

def Missing (P : Nat) (W : Int) : Prop :=
  ∀ {r : Nat→Bool}, ConsistentWord P r → wordDrift P r=(3,-3) →
    layerWidth P r≠W

theorem narrow (hP : P≤146) (a : Missing P 14) (b : Missing P 16) :
    DriftSpanBound P 3 := by
  intro r hc hd
  have hu := Vault.Short138.width_le16_of_le146 hP hc hd
  have hnn : 0≤layerWidth P r := by
    have h := botLayer_le_topLayer (w:=r) hc.pos_period
    unfold layerWidth
    omega
  obtain ⟨w,hp,hr,_,_⟩ := Vault.choose hc hd false 0 hnn
  have hs : (w.span : Int)=layerWidth P r := by
    simpa only [hp,hr,layerWidth] using w.span_cast
  have he := w.span_even
  have ha := a hc hd
  have hb := b hc hd
  omega

theorem no_physical (hP : P≤146) (hp : 6<P) (hnd : ¬104∣P)
    (a : Missing P 14) (b : Missing P 16) {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hx : v.1.natAbs=3) (hy : v.2.natAbs=3)
    (h : HighwayFrom s T P v) : False := by
  have hx' : v.1=3 ∨ v.1= -3 :=
    Int.natAbs_eq_natAbs_iff.mp (show v.1.natAbs=(3 : Int).natAbs from hx)
  have hy' : v.2=3 ∨ v.2= -3 :=
    Int.natAbs_eq_natAbs_iff.mp (show v.2.natAbs=(3 : Int).natAbs from hy)
  obtain ⟨U,z,hz,hu⟩ := diagonal_captured (narrow hP a b) (by omega) (by decide)
    ⟨hx',hy'⟩ hf h
  exact hnd (hu.1.period_dvd_of_diagonal104 hz h)

theorem width16_142 (hv : Vault.CrestScan.verify Vault.Crest142.budget
    Vault.Crest142.terminal 9 Triad.start=true) : Missing 142 16 :=
  Vault.Crest142.width16 hv

theorem width16_146 (hv : Vault.Full146.verify 10 Triad.start=true) : Missing 146 16 :=
  Vault.Full146.width16_of_check hv

#print axioms narrow
#print axioms no_physical
#print axioms width16_142
#print axioms width16_146
end LangtonsAnt.MidPeriod.CrestLater
