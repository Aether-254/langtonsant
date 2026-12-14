import TriadShape

/-!
# Choosing a cut and a canonical starting lane

Every wall length is a bit. A cyclic shift sorts any triple of bits.
Only the front cardinalities are transported back; a chosen seam, and
the clocks themselves, need not be transported to the opposite scan.
-/
namespace LangtonsAnt.RankPorts.Triad

def Ordered (x y z : Nat) := x ≤ y ∧ y ≤ z

namespace Word
variable (w : Word)

def orient (r : Rail) (k : Nat) (hk : k < w.P) : Word :=
  {w with anchor := w.anchor.turnBy r, cut := k, cut_lt := hk}

private theorem change_rail (a r b : Rail) (p : Point) :
    rail (a.turnBy r) p = b ↔ rail a p = b.turnBy r := by
  rw [rail_eq, rail_eq]
  cases a <;> cases r <;> cases b <;>
    simp [Rail.val,Rail.turnBy,Rail.next,Rail.prev] <;> omega

theorem orient_ids (r : Rail) (k : Nat) (hk : k < w.P) (t : Int) (b : Rail) :
    (w.orient r k hk).ids t b = w.ids t (b.turnBy r) := by
  have hh : Drift.classPhases vector w.P w.read (cell (w.anchor.turnBy r) t b) =
      Drift.classPhases vector w.P w.read (cell w.anchor t (b.turnBy r)) := by
    unfold Drift.classPhases
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,same_cell,same_cell,change_rail]
  simp only [ids, orient, Delay.ranked, hh]
  apply List.map_congr_left
  intro i _
  simp only [Delay.atRank, hh]

theorem orient_strip (r : Rail) (k : Nat) (hk : k < w.P) (s : Bool) (d : Nat) (b : Rail) :
    ((w.orient r k hk).strip s d b).length = (w.strip s d (b.turnBy r)).length := by
  simp only [strip,row,List.length_map,w.orient_ids]
  rfl

theorem orient_front (r : Rail) (k : Nat) (hk : k < w.P) (s : Bool) (d : Nat) (a : Bool)
    (b : Rail) : ((w.orient r k hk).front s d a b).length =
      (w.front s d a (b.turnBy r)).length := by
  simp only [front,ports,port,strip,row,List.length_map,List.filter_map,w.orient_ids]
  rfl

theorem orient_shape (r : Rail) (k : Nat) (hk : k < w.P) (s : Bool) (d : Nat) :
    shape ((w.orient r k hk).front s d) = rotate r (shape (w.front s d)) := by
  cases r <;> simp only [shape, orient_front,rotate,Rail.turnBy,Rail.next,Rail.prev]

theorem wall_bit (s : Bool) (r : Rail) : (w.strip s 0 r).length ≤ 1 := by
  simp only [strip,row,List.length_map,ids]
  rw [(Delay.ranked_perm w.drift nz _).length_eq,← w.drift]
  cases s
  · apply TwoCellDiagonal.botLayer_class_length_le_one_of_layer_zero w.ok w.zero
    simp [layer,weight,cell,layerAt]; omega
  · apply TwoCellDiagonal.topLayer_class_length_le_one_of_layer_zero w.ok w.zero
    simp [layer,weight,cell,layerAt]; omega

def Canonical (s : Bool) : Prop :=
  w.CutAway s ∧ Ordered (w.strip s 0 .red).length (w.strip s 0 .blue).length
    (w.strip s 0 .gold).length

theorem canonical (s : Bool) :
    ∃ r k hk, (w.orient r k hk).Canonical s := by
  obtain ⟨k,hk,he⟩ : ∃ k, k < w.P ∧ layer (wordPos w.read k) = w.layerAt (!s) 0 := by
    cases s
    · simpa [layerAt] using exists_topLayer_phase (w:=w.read) w.pos
    · simpa [layerAt] using exists_botLayer_phase (w:=w.read) w.pos
  have ha := w.wall_bit s .red
  have hb := w.wall_bit s .blue
  have hc := w.wall_bit s .gold
  suffices ∃ r, Ordered (w.strip s 0 (Rail.red.turnBy r)).length
      (w.strip s 0 (Rail.blue.turnBy r)).length (w.strip s 0 (Rail.gold.turnBy r)).length by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,k,hk,he,by simpa only [w.orient_strip] using hr⟩
  by_cases h : Ordered (w.strip s 0 .red).length (w.strip s 0 .blue).length
      (w.strip s 0 .gold).length
  · exact ⟨.red,h⟩
  by_cases h' : Ordered (w.strip s 0 .blue).length (w.strip s 0 .gold).length
      (w.strip s 0 .red).length
  · exact ⟨.blue,h'⟩
  · refine ⟨.gold,?_⟩
    simp only [Ordered,Rail.turnBy,Rail.prev] at h h' ⊢
    omega

end Word
end LangtonsAnt.RankPorts.Triad
