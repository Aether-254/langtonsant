import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Rays1
open AntSurgery AntSurgery.Grid Cert1

def rec3 : Grid.Record := ⟨109, 67, 129, ⟨44873, 46, 3⟩⟩
theorem one_3 : Grid.one rec3 54 32 = true := by decide +kernel
theorem zone_3 : zoneAndClear rec3 54 32 = true := by decide +kernel
theorem settled_3 : (cleanNode (-55, -35)).Settled (.reasons (fun _ => ⟨rec3.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec3 54 32 = (-55, -35) := by decide
  rw [← hp]
  exact clean_node_settled one_3 zone_3 (by decide)

def rec4 : Grid.Record := ⟨74, 41, 54, ⟨19388, 6, 0⟩⟩
theorem one_4 : Grid.one rec4 18 6 = true := by decide +kernel
theorem zone_4 : zoneAndClear rec4 18 6 = true := by decide +kernel
theorem settled_4 : (cleanNode (-56, -35)).Settled (.reasons (fun _ => ⟨rec4.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec4 18 6 = (-56, -35) := by decide
  rw [← hp]
  exact clean_node_settled one_4 zone_4 (by decide)

def rec11 : Grid.Record := ⟨44, 23, 51, ⟨11143, 6, 3⟩⟩
theorem one_11 : Grid.one rec11 10 16 = true := by decide +kernel
theorem zone_11 : zoneAndClear rec11 10 16 = true := by decide +kernel
theorem settled_11 : (cleanNode (-34, -7)).Settled (.reasons (fun _ => ⟨rec11.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec11 10 16 = (-34, -7) := by decide
  rw [← hp]
  exact clean_node_settled one_11 zone_11 (by decide)

def rec17 : Grid.Record := ⟨57, 52, 48, ⟨17274, 6, 0⟩⟩
theorem one_17 : Grid.one rec17 11 31 = true := by decide +kernel
theorem zone_17 : zoneAndClear rec17 11 31 = true := by decide +kernel
theorem settled_17 : (cleanNode (-46, -21)).Settled (.reasons (fun _ => ⟨rec17.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec17 11 31 = (-46, -21) := by decide
  rw [← hp]
  exact clean_node_settled one_17 zone_17 (by decide)

def rec18 : Grid.Record := ⟨51, 62, 48, ⟨14786, 56, 2⟩⟩
theorem one_18 : Grid.one rec18 6 39 = true := by decide +kernel
theorem zone_18 : zoneAndClear rec18 6 39 = true := by decide +kernel
theorem settled_18 : (cleanNode (-45, -23)).Settled (.reasons (fun _ => ⟨rec18.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec18 6 39 = (-45, -23) := by decide
  rw [← hp]
  exact clean_node_settled one_18 zone_18 (by decide)

end Cert1.Rays1
