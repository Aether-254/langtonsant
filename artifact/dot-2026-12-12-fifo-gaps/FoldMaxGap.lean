import FoldPeak

/-!
# Three interchangeable ways to find the sharp horizon

For a witnessed circuit the least productive horizon is both
the numerical maximum of the terminal labels in its phase orbit
and the exact common bound on the physical final-arrival gaps.
No preterminal durations are needed in either formula.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {X Y : Int} {v : Point} {B P t : Nat} {l : List Int}

theorem horizon_max (ht : test v P l=true) :
    ((orbit v P l).map (delay P)).max?=some (horizon v P l) := by
  apply List.max?_eq_some_iff.mpr
  constructor
  · obtain ⟨i,hi,he⟩ := horizon_attained ht
    exact List.mem_map.mpr ⟨_,orbit_mem.mpr ⟨i,hi,rfl⟩,he⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,hi,rfl⟩ := orbit_mem.mp hr
  exact (horizon_delay_iff ht).mp (Nat.le_refl _) i hi

theorem Snapshot.horizon_iff (h : Snapshot s X Y l t) (ht : test v P l=true) :
    horizon v P l≤B ↔ Gaps s X B := by
  rw [horizon_delay_iff ht]
  refine ⟨h.gaps ht,?_⟩
  intro hg i _
  obtain ⟨_,_,hc,hd,hb⟩ := hg i
  have hh := h.future ht (i+1)
  rw [Int.natCast_succ,←Int.add_assoc,elapsed] at hh
  rw [hc.unique (h.future ht i).final,hd.unique hh.final] at hb
  omega

theorem Snapshot.graph_iff (h : Snapshot s X Y l t) (ht : test v P l=true) :
    Code.find B l v.1.toNat=some (v,P) ↔ Gaps s X B := by
  rw [Code.find_eq,test_cutoff ht,h.horizon_iff ht]

theorem test_productive_iff (ht : test v P l=true) :
    Productive B l ↔ horizon v P l≤B := by
  constructor
  · intro hp
    have hk : (P:Int)≤(P:Int)*v.1 := by
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
        (show 1≤v.1 from (test_positive ht).1) (Int.natCast_nonneg P)
    have hs := (test_complete ht hk).snapshot
    exact (hs.horizon_iff ht).mpr (hs.bounded hp).gaps
  intro hb
  exact circuit_live ((test_cutoff ht).mpr hb)

theorem horizon_productive_iff (ht : test v P l=true) :
    horizon v P l≤B ↔ Prefix B l (deadline B) := by
  rw [←test_productive_iff ht,productive_iff]

theorem test_uniform_reset (ht : test v P l=true) (h : Productive B l)
    (n : Nat) : Settled (B-4) (climb P l n) :=
  test_four_slack ht ((horizon_delay_iff ht).mp ((test_productive_iff ht).mp h)) n

#print axioms horizon_max
#print axioms Snapshot.horizon_iff
#print axioms Snapshot.graph_iff
#print axioms test_productive_iff
#print axioms horizon_productive_iff
#print axioms test_uniform_reset

end LangtonsAnt.FreshPieces.Fold
