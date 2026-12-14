import VaultMass

/-! # Canonical rotations and two-step incidence estimates -/
namespace LangtonsAnt.RankPorts.Vault.Word
open Triad (Rail vector nz rail rail_eq same_cell)
variable (w : Word)

def orient (r : Rail) : Word :=
  {w with anchor := w.anchor.turnBy r}

private theorem change_rail (a r b : Rail) (p : Point) :
    rail (a.turnBy r) p = b ↔ rail a p = b.turnBy r := by
  rw [rail_eq, rail_eq]
  cases a <;> cases r <;> cases b <;>
    simp [Rail.val,Rail.turnBy,Rail.next,Rail.prev] <;> omega

theorem orient_ids (r : Rail) (t : Int) (b : Rail) :
    (w.orient r).ids t b = w.ids t (b.turnBy r) := by
  have hh : Drift.classPhases vector w.P w.read (Triad.cell (w.anchor.turnBy r) t b) =
      Drift.classPhases vector w.P w.read (Triad.cell w.anchor t (b.turnBy r)) := by
    unfold Drift.classPhases
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,same_cell,same_cell,change_rail]
  simp only [ids, orient, Delay.ranked, hh]
  apply List.map_congr_left
  intro i _
  simp only [Delay.atRank, hh]

theorem orient_strip (r : Rail) (s : Bool) (d : Nat) (b : Rail) :
    ((w.orient r).strip s d b).length = (w.strip s d (b.turnBy r)).length := by
  simp only [strip,row,List.length_map,w.orient_ids]
  rfl

theorem orient_front (r : Rail) (s : Bool) (d : Nat) (a : Bool)
    (b : Rail) : ((w.orient r).front s d a b).length =
      (w.front s d a (b.turnBy r)).length := by
  simp only [front,Triad.ports,port,strip,row,List.length_map,List.filter_map,w.orient_ids]
  rfl

theorem orient_shape (r : Rail) (s : Bool) (d : Nat) :
    Triad.shape ((w.orient r).front s d) = Triad.rotate r (Triad.shape (w.front s d)) := by
  cases r <;> simp only [Triad.shape, orient_front,Triad.rotate,Rail.turnBy,Rail.next,Rail.prev]

theorem wall_bit (s : Bool) (r : Rail) : (w.strip s 0 r).length ≤ 1 := by
  simp only [strip,row,List.length_map,ids]
  rw [(Delay.ranked_perm w.drift nz _).length_eq,← w.drift]
  cases s
  · apply TwoCellDiagonal.botLayer_class_length_le_one_of_layer_zero w.ok w.zero
    simp [layer,weight,Triad.cell,layerAt]; omega
  · apply TwoCellDiagonal.topLayer_class_length_le_one_of_layer_zero w.ok w.zero
    simp [layer,weight,Triad.cell,layerAt]; omega

def Canonical (s : Bool) : Prop :=
  s = w.side ∧ Triad.Ordered (w.strip s 0 .red).length (w.strip s 0 .blue).length
    (w.strip s 0 .gold).length

theorem canonical {s : Bool} (hs : s = w.side) :
    ∃ r, (w.orient r).Canonical s := by
  have ha := w.wall_bit s .red
  have hb := w.wall_bit s .blue
  have hc := w.wall_bit s .gold
  suffices ∃ r, Triad.Ordered (w.strip s 0 (Rail.red.turnBy r)).length
      (w.strip s 0 (Rail.blue.turnBy r)).length (w.strip s 0 (Rail.gold.turnBy r)).length by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,hs,by simpa only [w.orient_strip] using hr⟩
  by_cases h : Triad.Ordered (w.strip s 0 .red).length (w.strip s 0 .blue).length
      (w.strip s 0 .gold).length
  · exact ⟨.red,h⟩
  by_cases h' : Triad.Ordered (w.strip s 0 .blue).length (w.strip s 0 .gold).length
      (w.strip s 0 .red).length
  · exact ⟨.blue,h'⟩
  · refine ⟨.gold,?_⟩
    simp only [Triad.Ordered,Rail.turnBy,Rail.prev] at h h' ⊢
    omega

theorem face_valid (s : Bool) (d : Nat) : Triad.valid (Triad.shape (w.front s d)) := w.front_equal s d

def beyond (s : Bool) (d : Nat) := Triad.shape (Triad.ports false (w.strip s d))

theorem beyond_total (s : Bool) (d : Nat) : Triad.total (w.beyond s d) = w.cross s d :=
  w.far_flow s d true

theorem beyond_valid (s : Bool) (d : Nat) : Triad.valid (w.beyond s d) := by
  change Triad.flow (Triad.ports false (w.strip s d)) true = Triad.flow (Triad.ports false (w.strip s d)) false
  rw [w.far_flow, w.far_flow]

theorem beyond_match (ht : w.Trimmed) {s : Bool} (hs : s = w.side) {d : Nat} (hd : d < w.depth) :
    Triad.compatible (odd d) (Triad.shape (w.front s d)) (w.beyond s d) = true := by
  exact Triad.compatible_ok (w.strip_legal ht hs hd)

theorem beyond_shape (s : Bool) (d : Nat) :
    Triad.shape (w.front s (d+1)) = Triad.shiftShape s (odd d) (w.beyond s d) := by
  rw [w.front_shape s d, Triad.shape_send]
  rfl

theorem need (ht : w.Trimmed) {s : Bool} (hs : s = w.side) (d n : Nat)
    (hd : d ≤ n) (hn : n ≤ w.depth) :
    w.mass s d + Triad.reserve (n-d) (odd d) (Triad.shape (w.front s d)) ≤ w.mass s n := by
  have hw := w.depth_le
  by_cases heq : d=n
  · subst d;simp [Triad.reserve]
  have hy : 0 < Triad.total (w.beyond s d) := by
    rw [w.beyond_total]; exact w.cross_pos s (by omega)
  have h := w.beyond_match ht hs (d:=d) (by omega)
  have h₁ := (Triad.first_ok h (w.face_valid s d) (w.beyond_valid s d) hy).1
  rw [w.beyond_total] at h₁
  rw [Triad.reserve]
  split
  next =>
    rw [show d = n by omega]
    omega
  next =>
    split
    next =>
      rw [show n = d+1 by omega, w.mass_step]
      omega
    next =>
      have hz : 0 < Triad.total (w.beyond s (d+1)) := by
        rw [w.beyond_total]; exact w.cross_pos s (by omega)
      have h' := w.beyond_match ht hs (d:=d+1) (by omega)
      have he : odd (d+1) = !(odd d) := by
        by_cases h : d%2=1
        · simp [odd, h, show (d+1)%2 ≠ 1 by omega]
        · simp [odd, h, show (d+1)%2 = 1 by omega]
      rw [he, w.beyond_shape s d] at h'
      have h₂ := Triad.pair_ok (w.face_valid s d) (w.beyond_valid s d)
        (w.beyond_valid s (d+1)) hy hz h h'
      rw [w.beyond_total, w.beyond_total] at h₂
      have h₃ := w.mass_gap s (d := d+1+1) (n := n) (by omega) (by omega)
      rw [w.mass_step, w.mass_step] at h₃
      omega

end LangtonsAnt.RankPorts.Vault.Word
