import WideMass

namespace LangtonsAnt.RankPorts.WideBand
open WideWord
def recut (w : WideWord) (k : Nat) (hk : k < w.P) :=
  {w with cut := k, cut_lt := hk}

theorem seam (w : WideWord) (s : Bool) :
    ∃ k, ∃ hk : k < w.P, (recut w k hk).CutAway s := by
  cases s
  · obtain ⟨i, hi, ht⟩ := exists_topLayer_phase (w := w.read) w.pos
    refine ⟨i, hi, ?_⟩
    change layer (wordPos w.read i) = w.layerAt true 0
    simp [layerAt, ht]
  · obtain ⟨i, hi, ht⟩ := exists_botLayer_phase (w := w.read) w.pos
    refine ⟨i, hi, ?_⟩
    change layer (wordPos w.read i) = w.layerAt false 0
    simp [layerAt, ht]

theorem shape_recut (w : WideWord) (s : Bool) (d k : Nat) (hk : k < w.P) :
    shape ((recut w k hk).front s d) = shape (w.front s d) := by
  simp only [shape, front, ports, port, strip, row, List.filter_map, List.length_map]
  rfl

theorem shape_send (H : WideHorizon) (s p : Bool) (f : Ports Int) :
    shape (H.send s p f) = shape (transfer s p f) := by
  simp only [shape, WideHorizon.send, transfer, List.length_map]


end LangtonsAnt.RankPorts.WideBand
