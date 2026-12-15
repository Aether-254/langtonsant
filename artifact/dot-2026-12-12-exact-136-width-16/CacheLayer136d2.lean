import Exact136SmallRoots
import CursorCache

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false

private def payload_0_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,2147483648,129⟩] else [⟨0,16384,129⟩]) else (if side then [⟨0,16384,195⟩] else [⟨1,2147483648,195⟩])), 1, 2, 0⟩

def cache_0_0 : Work := Work.root p136_0.q 10 payload_0_0

theorem cache_0_0_correct : ((p136_0).take 1).step=cache_0_0 := by
  have h : (((p136_0).take 1).step).cursor = payload_0_0 := asTuple_injective (by rfl)
  change Work.root p136_0.q 10 (((p136_0).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,16384,129⟩] else []) else (if side then [] else [⟨0,16384,195⟩])), 1, 1, 0⟩

def cache_0_1 : Work := Work.root p136_0.q 10 payload_0_1

theorem cache_0_1_correct : ((p136_0).drop 1).step=cache_0_1 := by
  have h : (((p136_0).drop 1).step).cursor = payload_0_1 := asTuple_injective (by rfl)
  change Work.root p136_0.q 10 (((p136_0).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,2147483648,129⟩] else [⟨0,16384,129⟩]) else (if side then [⟨0,16384,59⟩] else [⟨1,2147483648,59⟩])), 1, 2, 0⟩

def cache_1_0 : Work := Work.root p136_1.q 10 payload_1_0

theorem cache_1_0_correct : ((p136_1).take 1).step=cache_1_0 := by
  have h : (((p136_1).take 1).step).cursor = payload_1_0 := asTuple_injective (by rfl)
  change Work.root p136_1.q 10 (((p136_1).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,16384,129⟩] else []) else (if side then [] else [⟨0,16384,59⟩])), 1, 1, 0⟩

def cache_1_1 : Work := Work.root p136_1.q 10 payload_1_1

theorem cache_1_1_correct : ((p136_1).drop 1).step=cache_1_1 := by
  have h : (((p136_1).drop 1).step).cursor = payload_1_1 := asTuple_injective (by rfl)
  change Work.root p136_1.q 10 (((p136_1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,2147483648,129⟩] else [⟨0,16384,129⟩]) else (if side then [⟨0,16384,195⟩] else [⟨1,2147483648,195⟩])), 1, 2, 0⟩

def cache_2_0 : Work := Work.root p136_2.q 9 payload_2_0

theorem cache_2_0_correct : ((p136_2).take 1).step=cache_2_0 := by
  have h : (((p136_2).take 1).step).cursor = payload_2_0 := asTuple_injective (by rfl)
  change Work.root p136_2.q 9 (((p136_2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,16384,129⟩] else []) else (if side then [] else [⟨0,16384,195⟩])), 1, 1, 0⟩

def cache_2_1 : Work := Work.root p136_2.q 9 payload_2_1

theorem cache_2_1_correct : ((p136_2).drop 1).step=cache_2_1 := by
  have h : (((p136_2).drop 1).step).cursor = payload_2_1 := asTuple_injective (by rfl)
  change Work.root p136_2.q 9 (((p136_2).drop 1).step).cursor = _
  rw [h] <;> rfl


end LangtonsAnt.RankPorts.ChartWork
