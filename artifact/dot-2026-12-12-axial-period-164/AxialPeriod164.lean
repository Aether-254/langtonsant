import AxialCapPair
import AxialRailBottomSeventeen
import AxialRailTopTwentyOne

namespace LangtonsAnt
open AxialRails.Search

theorem HighwayFrom.axial_period_ge_164 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 164≤P :=
  AxialRails.axial_period_ge_164_of_cap_pair Stream.bottomSeventeen
    Stream.topTwentyOne h hf hp hv

theorem ConsistentWord.axial_period_ge_164 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) :
    164≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_164
    (wordRealization_finite P w) h.period_pos hv

theorem HighwayFrom.axial_candidate_below_168 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<168)
    (hv : v.1=0 ∨ v.2=0) : TwoCellAxialDrift v ∧ P=164 := by
  obtain ⟨hv',hcases⟩ := Period104Certified.axial_candidates_below_168 hf hp hP h hv
  have hmin := h.axial_period_ge_164 hf hp hv
  exact ⟨hv',by omega⟩

/-- A putative east two-cell period-164 word must occupy either ten
or eleven transverse levels. No positive word is asserted here. -/
theorem AxialRails.east_frame_at_164 {w : Nat → Bool}
    (h : ConsistentWord 164 w) (hd : wordDrift 164 w=(2,0)) :
    ∃ l u : Int, 9≤u-l ∧ u-l≤10 ∧ TwoCellAxial.nCnt 164 w (l-1)=0 ∧
      TwoCellAxial.nCnt 164 w u=0 ∧ (∀ y, l≤y → y<u → 0<TwoCellAxial.nCnt 164 w y) := by
  obtain ⟨l,u,hlen,hl,hu,hp,_⟩ := TwoCellAxial.cut_frame_nine h hd
  have hc := AxialRails.cap_pair_frame Stream.bottomSeventeen Stream.topTwentyOne
    h hd (by omega) hl hu hp
  dsimp at hc
  exact ⟨l,u,hlen,by omega,hl,hu,hp⟩

#print axioms HighwayFrom.axial_period_ge_164
#print axioms ConsistentWord.axial_period_ge_164
#print axioms HighwayFrom.axial_candidate_below_168
#print axioms AxialRails.east_frame_at_164
end LangtonsAnt
