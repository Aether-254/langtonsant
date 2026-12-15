import SealMount

/-!
# The literal twenty-four-site silhouette

These are Cartesian coordinates. Fourteen are in the live footprint
and ten more are on the required stripes. Every listed site is tested,
and every unlisted site of the stripes and live footprint must be
white. No assertion is made for a matching subset alone.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def crown : List Point :=
  [(0,-1),(0,1),(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),
   (3,0),(3,2),(4,1),(4,2),(5,2),
   (-2,0),(-1,-1),(-1,2),(-1,3),(-1,4),(-1,7),(-1,9),(0,4),(0,7),(0,8)]

private instance (p : Point) : Decidable (Lines 0 0 p) := by
  unfold Lines
  infer_instance

private instance (p : Point) : Decidable (SeedLive 0 (-2) p) := by
  unfold SeedLive
  infer_instance

theorem crown_sites :
    crown.length=24 ∧ crown.Nodup ∧ (∀ p∈crown, Lines 0 0 p ∨ SeedLive 0 (-2) p) ∧
    (crown.filter (fun p => decide (SeedLive 0 (-2) p))).length=14 := by
  decide +kernel

theorem crown_chart : Chart crown := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem crown_iff {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n, Placed crown s n := crown_chart.criterion hf

theorem crown_regular {s : State} (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ (r : Direction) (T : Nat) (v : Point), ∀ k : Nat,
      Mounted crown s (T+104*k) r (v.1-2*(k:Int),v.2+2*(k:Int)) :=
  crown_chart.regular hf hs

#print axioms crown_sites
#print axioms crown_chart
#print axioms crown_iff
#print axioms crown_regular
end LangtonsAnt.Pigment.Seal
