import LoomCross

/-! # The unique extremal binary crossing word -/
namespace LangtonsAnt.Loom

def record : Bits :=
  [false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem unique_checked : cover (record::banned) 21 [] = true := by decide +kernel

theorem record_of_clean {v : Bits} (hv : ¬ Bad banned v) (hl : 21 ≤ v.length) :
    v = record := by
  have hb : Bad (record::banned) v := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_lt.mpr hl (cover_bound unique_checked h)
  obtain ⟨u,hu,he⟩ := hb
  rcases List.mem_cons.mp hu with rfl|h
  · apply (he.eq_of_length _).symm
    have hx := cover_bound cover_checked hv
    change 21=v.length
    omega
  · exact (hv ⟨u,h,he⟩).elim

/-- There is no choice of port pattern at equality; no direction
or parity normalization is needed to read it. -/
theorem extremal {s : State} {L : Int} {n : Nat} (hw : Strip L s n) (Z : Int) :
    crossings Z s n = 21 ↔ trace L Z s n = record := by
  rw [← trace_length L]
  constructor
  · exact fun h => record_of_clean (trace_clean hw Z) (Nat.le_of_eq h.symm)
  · intro h
    rw [h]
    rfl

end LangtonsAnt.Loom
