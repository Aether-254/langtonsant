import QuietRankBias

/-!
# A finite prefix meeting the guarantee

For QuietRank's three selected sites on a finite seed, the
profile's prefix contribution is exactly the restricted area.
This is one example only, not a global sharpness claim.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RankArea (sample exampleSites exampleBoard example_trace)
open RangePower.Root.Phase (part total)
open HueArea (count)
open Tubes (area)

theorem sample_split : past sample 15 exampleSites=29 ∧ future sample 15 exampleSites=35 := by
  have he : past sample 15 exampleSites=29 := by decide
  have hu := split example_trace.2.nodup example_trace.2.changed
  have hc : RankArea.cost sample 15 exampleSites=16 := by decide
  exact ⟨he,by omega⟩

theorem sample_prefix : area (count sample exampleSites) 0 16=29 := by
  have he : count sample exampleSites=fun i =>
      (exampleSites.filter (fun p => decide
        (exampleBoard.toState.board p≠(exampleBoard.run i).toState.board p))).length := by
    funext i
    rw [exampleBoard.toState_run]
    rfl
  rw [he]
  decide

theorem sample_equal :
    clipped sample 15 exampleSites 0 16=area (count sample exampleSites) 0 16 := by
  rw [sample_prefix]
  exact (previous example_trace.2.nodup example_trace.2.changed).trans sample_split.1

end LangtonsAnt.BlackCountBound.Sluice.RankClip
