import QuietRankPrefix

/-!
# Separate prefix and future bounds

The prefix [0,n+1) includes snapshot n. The future interval
[n+1,2n+3) does not. Both charge the same fixed set of sites
chosen at n, not a different reference or target per snapshot.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open HueArea (count)
open RankArea (cost)
open XorArea (support support_mem nodup)
open Tubes (area)

variable {s : State} {xs : List Point} {n : Nat}

theorem prefix_only (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    past s n xs≤area (count s xs) 0 (n+1) ∧
    2*cost s n xs≤area (count s xs) 0 (n+1)+mismatch s n xs := by
  have ha := window hd hb 0 (n+1)
  rw [previous hd hb] at ha
  have := past_bias hd hb
  rw [bias_eq hb] at this
  exact ⟨ha,by omega⟩

theorem future_only (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    future s n xs≤area (count s xs) (n+1) (2*n+3) ∧
    2*cost s n xs≤area (count s xs) (n+1) (2*n+3)+mismatch s n xs+2*current s n xs := by
  have ha := window hd hb (n+1) (2*n+3)
  rw [later hd hb] at ha
  have := future_bias hd hb
  rw [bias_eq hb,head_eq] at this
  exact ⟨ha,by omega⟩

theorem prefix_hamming (s : State) (n : Nat) :
    let xs := support s n
    2*cost s n xs≤area (fun i => (support s i).length) 0 (n+1)+mismatch s n xs := by
  have hb : ∀ p∈support s n, s.board p≠(run s n).board p := fun _ hp => support_mem.mp hp
  have ht := past_bias (nodup s n) hb
  rw [bias_eq hb,←previous (nodup s n) hb] at ht
  exact Nat.le_trans ht (Nat.add_le_add_right (global_window s n _ _) _)

theorem future_hamming (s : State) (n : Nat) :
    let xs := support s n
    2*cost s n xs≤area (fun i => (support s i).length) (n+1) (2*n+3)+
      mismatch s n xs+2*current s n xs := by
  have hb : ∀ p∈support s n, s.board p≠(run s n).board p := fun _ hp => support_mem.mp hp
  have ht := future_bias (nodup s n) hb
  rw [bias_eq hb,head_eq,←later (nodup s n) hb] at ht
  exact Nat.le_trans ht (Nat.add_le_add_right (Nat.add_le_add_right (global_window s n _ _) _) _)

end LangtonsAnt.BlackCountBound.Sluice.RankClip
