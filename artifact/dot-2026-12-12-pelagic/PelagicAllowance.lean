import PelagicEven

/-!
# Paying one extra unit at each exposed wall

The most expensive inward base tariff requires a crowded, unaligned
outward face. With no outward spare this forces five visits on the wall.
With one outward spare the factor-of-three bound already forces two.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Wall
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {b : Bool}

theorem outside (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Ray.Roster P r (row P r b 2)) :
    2 ≤ visits P r (row P r b 0) + (q.extra b).length := by
  rcases one_or_two h hz b with ⟨i,s⟩|h₂
  · have := Ray.outward s q
    have hm : 0 < visits P r (row P r b 0) :=
      List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
    omega
  · change 2 ≤ visits P r (row P r b 0) at h₂
    omega

theorem crowded_wall (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r (row P r b 2)) (hm : q.matched b=2) (ha : q.align=false) :
    3 ≤ visits P r (row P r b 0) + (q.extra b).length := by
  have he : neighbor (row P r b 2) b = row P r b 0 := by
    cases b <;> simp [neighbor,row] <;> omega
  have hv : count P r (neighbor (row P r b 2) b) (!b) ≤ visits P r (row P r b 0) := by
    rw [he]
    have hp : count P r (row P r b 0) b + count P r (row P r b 0) (!b) =
        visits P r (row P r b 0) := Spark.total _ _ _ _ _
    omega
  by_cases hw : (q.extra b).length=0
  · have := (pressure h hz hk q hw hm ha).1
    omega
  · have hp := neighbor_bound h hz q.odd b
    rw [q.charge,hm] at hp
    omega

theorem direct (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r (row P r b 2)) :
    (if b then 7 else 8) + Gulf.cost q (!b) ≤
      2*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  have ho := outside h hz q
  have hf := crowded_wall h hz hk q
  have hp : q.matched (!b)+q.matched b=2 := by
    have := q.count
    cases b <;> simp <;> omega
  have hw : visits P r (row P r b 2)=4+(q.extra b).length+(q.extra (!b)).length := by
    have := q.total_eq
    cases b <;> simp <;> omega
  have hx : (if b then 7 else 8) + Gulf.base (!b) (q.matched (!b)) q.align ≤
      2*(visits P r (row P r b 0)+(q.extra b).length)+8 := by
    by_cases hm : q.matched (!b)=0 ∧ q.align=false
    · have := hf (by omega) hm.2
      simp [Gulf.base,hm.1,hm.2]
      repeat' first | split | omega
    · have hc : Gulf.base (!b) (q.matched (!b)) q.align ≤ if b then 5 else 4 := by
        unfold Gulf.base
        cases b <;> simp at hm ⊢ <;> grind
      split at hc <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega
  unfold Gulf.cost Gulf.fee
  omega

end LangtonsAnt.OddTransit.Pelagic
