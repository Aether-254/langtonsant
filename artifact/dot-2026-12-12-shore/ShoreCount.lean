import ShoreLast

/-! # Exact directional traffic for a two-transit roster -/
namespace LangtonsAnt.OddTransit.Ray.Roster
open TwoCellDiagonal Wall RankPorts.Pressure
variable {P : Nat} {r : Nat → Bool} {t : Int} (q : Roster P r t)

private theorem charge_le (b : Bool) :
    RankPorts.Pressure.count P r t b ≤ 1 + q.matched b + (q.extra b).length := by
  let f := fun i => beta r i == b
  let xs := [q.up,q.down,q.wu,q.wd].filter f
  have hl : xs.length = 1 + q.matched b := by
    cases e : beta r q.wu <;> cases d : beta r q.wd <;> cases b <;>
      simp [xs,f,q.up_beta,q.down_beta,matched,e,d]
  have hs : (layerPhases P r t).filter f ⊆ xs ++ q.extra b := by
    intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    rcases q.touch (b:=b) hm (.inr (beq_iff_eq.mp hf)) with he|he|he|he|he
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨by simp [he],hf⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨by simp [he],hf⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨by simp [he],hf⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨by simp [he],hf⟩))
    · exact List.mem_append.mpr (.inr he)
  rw [← hl,← List.length_append]
  have hn : ((layerPhases P r t).filter f).Nodup := (List.nodup_range.filter _).filter _
  exact hn.length_le_of_subset hs

theorem charge (b : Bool) :
    RankPorts.Pressure.count P r t b = 1 + q.matched b + (q.extra b).length := by
  have ht : RankPorts.Pressure.count P r t false + RankPorts.Pressure.count P r t true =
      visits P r t := Spark.total _ _ _ _ false
  have := q.total
  have := q.count
  have := q.charge_le false
  have := q.charge_le true
  cases b <;> omega

theorem total_eq :
    visits P r t = 4 + (q.extra false).length + (q.extra true).length := by
  have ht : RankPorts.Pressure.count P r t false + RankPorts.Pressure.count P r t true =
      visits P r t := Spark.total _ _ _ _ false
  rw [q.charge,q.charge] at ht
  have := q.count
  omega

theorem extras_two (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hv : visits P r t ≤ 7) : (q.extra false).length + (q.extra true).length ≤ 2 := by
  have := (odd_row h hd q.odd false).1
  have := q.total_eq
  omega

end LangtonsAnt.OddTransit.Ray.Roster
