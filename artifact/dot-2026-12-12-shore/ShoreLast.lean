import PressurePair
import TideFees

/-!
# Unmatched white phases are the last visit to their class

A low odd row contains exactly two black phases and their distinct
white predecessors. Any other phase has even rank and no successor
in its translation class. This argument is independent of the
number of lanes.
-/
namespace LangtonsAnt.OddTransit.Ray.Roster
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat} {b a : Bool}

theorem unique_before (h : ConsistentWord P r) {u : Nat} (hi : i < P) (hj : j < P)
    (ei : predecessor P r u i) (ej : predecessor P r u j) : i=j :=
  Drift.stableRank_injective_on_class (c:=wordPos r u) rfl h.2.1
    (Drift.mem_classPhases.mpr ⟨hi,ei.1⟩) (Drift.mem_classPhases.mpr ⟨hj,ej.1⟩)
    (Nat.add_right_cancel (ei.2.trans ej.2.symm))

variable (q : Roster P r t)

theorem extra_last (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hi : i ∈ q.extra b) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r j) (wordPos r i)) :
    Drift.stableRank P r j ≤ Drift.stableRank P r i := by
  obtain ⟨mi,_,_,n₁,n₂,_⟩ := q.eligible hi
  obtain ⟨li,ei⟩ := mem_layerPhases.mp mi
  have mj := Drift.mem_classPhases.mpr ⟨hj,hc⟩
  have hj' := Drift.stableRank_lt_class_length rfl h.2.1 mj
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,mk,hk⟩ := Drift.stableRank_surjective_on_class (c:=wordPos r i)
    rfl h.2.1 (r:=Drift.stableRank P r i+1) (by omega)
  obtain ⟨lk,ck⟩ := Drift.mem_classPhases.mp mk
  have mem : k ∈ layerPhases P r t :=
    mem_layerPhases.mpr ⟨lk,(layer_eq_of_sameClass hz ck).trans ei⟩
  have hp : predecessor P r k i := ⟨ck.symm,hk.symm⟩
  have hb : r k=true := by
    have hw := q.white hi
    rw [Drift.consistentWord_stableRank_color h li] at hw
    rw [Drift.consistentWord_stableRank_color h lk,decide_eq_true_eq]
    simp only [decide_eq_false_iff_not] at hw
    omega
  rcases q.dark _ mem hb with e|e
  · rw [e] at hp
    exact n₁ (unique_before h li (mem_layerPhases.mp q.wu_mem).1 hp q.wu_pre)
  · rw [e] at hp
    exact n₂ (unique_before h li (mem_layerPhases.mp q.wd_mem).1 hp q.wd_pre)

theorem extra_unique (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hi : i ∈ q.extra b) (hj : j ∈ q.extra a)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r j) (wordPos r i)) : i=j := by
  have li := (mem_layerPhases.mp (q.eligible hi).1).1
  have lj := (mem_layerPhases.mp (q.eligible hj).1).1
  have hr := Nat.le_antisymm (q.extra_last h hz hj li hc.symm) (q.extra_last h hz hi lj hc)
  exact Drift.stableRank_injective_on_class (c:=wordPos r i) rfl h.2.1
    (Drift.mem_classPhases.mpr ⟨li,hc.symm.trans hc⟩)
    (Drift.mem_classPhases.mpr ⟨lj,hc⟩) hr

theorem extra_after (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hi : i ∈ q.extra b) (hj : j ∈ layerPhases P r t) (hb : r j=true)
    (hl : Light.lane P r i = Light.lane P r j) :
    Drift.stableRank P r j < Drift.stableRank P r i := by
  obtain ⟨li,ei⟩ := mem_layerPhases.mp (q.eligible hi).1
  obtain ⟨lj,ej⟩ := mem_layerPhases.mp hj
  have hc := (Light.same_lane_iff hz).mpr ⟨ej.trans ei.symm,hl.symm⟩
  have hle := q.extra_last h hz hi lj hc
  have hw := q.white hi
  rw [Drift.consistentWord_stableRank_color h li] at hw
  rw [Drift.consistentWord_stableRank_color h lj] at hb
  exact Nat.lt_of_le_of_ne hle (by intro he;rw [he,hw] at hb;contradiction)

end LangtonsAnt.OddTransit.Ray.Roster
