import ShuttleGate
import ShuttlePanel

/-! # The 24 lower-half-plane marks of the terminal tile -/
namespace LangtonsAnt.Shuttle

def plate : List Point :=
  (highwaySeed.run 80).black.filter (fun p => decide (p.2 ≤ -2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem plate_check : plate.length=24 ∧ plate.Nodup ∧
    (∀ p ∈ plate, -3 ≤ p.1 ∧ p.1 ≤ 4 ∧ -8 ≤ p.2 ∧ p.2 ≤ -2) ∧
    (0,-8) ∈ plate ∧ (-3,-2) ∈ plate ∧ (4,-4) ∈ plate := by decide +kernel

theorem plate_mem (p : Point) :
    p ∈ plate ↔ p.2 ≤ -2 ∧ (run anchor 80).board p=true := by
  rw [anchor,← FiniteState.toState_run]
  simp only [plate,List.mem_filter,decide_eq_true_eq,FiniteState.toState,and_comm]

def tile (Y : Int) := plate.map (addPoint (offset Y))

theorem tile_len (Y : Int) : (tile Y).length=24 := by
  rw [tile,List.length_map,plate_check.1]

set_option maxRecDepth 30000 in
theorem tile_nodup (Y : Int) : (tile Y).Nodup := by
  unfold tile
  refine injective_list plate_check.2.1 (addPoint (offset Y)) ?_
  intro p q e
  have he := congrArg (fun z => subPoint z (offset Y)) e
  simpa only [subPoint_addPoint] using he

set_option maxRecDepth 30000 in
theorem tile_mem (Y : Int) (p : Point) :
    p ∈ tile Y ↔ p.2 ≤ Y ∧ (gate Y).board p=true := by
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hy,hb⟩ := (plate_mem q).mp hq
    refine ⟨?_,?_⟩
    · change Y+2+q.2 ≤ Y
      omega
    · simpa only [gate,translate,subPoint_addPoint] using hb
  · rintro ⟨hy,hb⟩
    simp only [gate,translate] at hb
    rw [tile,List.mem_map]
    refine ⟨subPoint p (offset Y),(plate_mem (subPoint p (offset Y))).mpr ⟨?_,hb⟩,addPoint_subPoint (offset Y) p⟩
    change p.2-(Y+2) ≤ -2
    omega

theorem tile_box (Y : Int) (p : Point) (hp : p ∈ tile Y) :
    0 ≤ p.1 ∧ p.1 ≤ 7 ∧ Y-6 ≤ p.2 ∧ p.2 ≤ Y := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have hh := plate_check.2.2.1 q hq
  simp only [offset,addPoint]
  omega

theorem tile_extremes (Y : Int) :
    (3,Y-6) ∈ tile Y ∧ (0,Y) ∈ tile Y ∧ (7,Y-2) ∈ tile Y := by
  obtain ⟨hb,hl,hr⟩ := plate_check.2.2.2
  refine ⟨List.mem_map.mpr ⟨(0,-8),hb,?_⟩, List.mem_map.mpr ⟨(-3,-2),hl,?_⟩,
    List.mem_map.mpr ⟨(4,-4),hr,?_⟩⟩ <;>
    apply Prod.ext <;> simp only [offset,addPoint] <;> omega

end LangtonsAnt.Shuttle
