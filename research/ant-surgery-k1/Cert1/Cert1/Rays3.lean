import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Rays3
open AntSurgery AntSurgery.Grid Cert1

def rec0 : Grid.Record := ⟨76, 36, 66, ⟨19004, 6, 0⟩⟩
theorem one_0 : Grid.one rec0 29 12 = true := by decide +kernel
theorem zone_0 : zoneAndClear rec0 29 12 = true := by decide +kernel
theorem settled_0 : (cleanNode (-47, -24)).Settled (.reasons (fun _ => ⟨rec0.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec0 29 12 = (-47, -24) := by decide
  rw [← hp]
  exact clean_node_settled one_0 zone_0 (by decide)

def rec14 : Grid.Record := ⟨69, 46, 99, ⟨18297, 6, 3⟩⟩
theorem one_14 : Grid.one rec14 14 18 = true := by decide +kernel
theorem zone_14 : zoneAndClear rec14 14 18 = true := by decide +kernel
theorem settled_14 : (cleanNode (-55, -28)).Settled (.reasons (fun _ => ⟨rec14.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec14 14 18 = (-55, -28) := by decide
  rw [← hp]
  exact clean_node_settled one_14 zone_14 (by decide)

def rec15 : Grid.Record := ⟨94, 58, 62, ⟨25096, 6, 0⟩⟩
theorem one_15 : Grid.one rec15 27 19 = true := by decide +kernel
theorem zone_15 : zoneAndClear rec15 27 19 = true := by decide +kernel
theorem settled_15 : (cleanNode (-67, -39)).Settled (.reasons (fun _ => ⟨rec15.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec15 27 19 = (-67, -39) := by decide
  rw [← hp]
  exact clean_node_settled one_15 zone_15 (by decide)

def rec16 : Grid.Record := ⟨78, 29, 82, ⟨19734, 46, 0⟩⟩
theorem one_16 : Grid.one rec16 35 11 = true := by decide +kernel
theorem zone_16 : zoneAndClear rec16 35 11 = true := by decide +kernel
theorem settled_16 : (cleanNode (-43, -18)).Settled (.reasons (fun _ => ⟨rec16.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec16 35 11 = (-43, -18) := by decide
  rw [← hp]
  exact clean_node_settled one_16 zone_16 (by decide)

def rec19 : Grid.Record := ⟨40, 53, 48, ⟨12840, 56, 2⟩⟩
theorem one_19 : Grid.one rec19 4 40 = true := by decide +kernel
theorem zone_19 : zoneAndClear rec19 4 40 = true := by decide +kernel
theorem settled_19 : (cleanNode (-36, -13)).Settled (.reasons (fun _ => ⟨rec19.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec19 4 40 = (-36, -13) := by decide
  rw [← hp]
  exact clean_node_settled one_19 zone_19 (by decide)

def rec20 : Grid.Record := ⟨40, 53, 48, ⟨12884, 56, 2⟩⟩
theorem one_20 : Grid.one rec20 4 41 = true := by decide +kernel
theorem zone_20 : zoneAndClear rec20 4 41 = true := by decide +kernel
theorem settled_20 : (cleanNode (-36, -12)).Settled (.reasons (fun _ => ⟨rec20.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec20 4 41 = (-36, -12) := by decide
  rw [← hp]
  exact clean_node_settled one_20 zone_20 (by decide)

end Cert1.Rays3
