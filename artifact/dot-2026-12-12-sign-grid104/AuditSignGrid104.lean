import SignGrid104

namespace LangtonsAnt.SignTrace.Grid.Classified

example : Period104SpanBound := fun h hd => RankPorts.layerWidth_le_thirteen h hd

example {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, ∀ i j, T≤i → T≤j →
      (run s i).pos=(run s j).pos → (run s (i+104)).pos=(run s (j+104)).pos :=
  forward hf

#print axioms width
#print axioms period
#print axioms forward
#print axioms comparisons
#print axioms metric
#print axioms not_standard
#print axioms conjecture

end LangtonsAnt.SignTrace.Grid.Classified
