import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Rays2
open AntSurgery AntSurgery.Grid Cert1

def rec2 : Grid.Record := ⟨69, 34, 87, ⟨14113, 6, 3⟩⟩
theorem one_2 : Grid.one rec2 20 6 = true := by decide +kernel
theorem zone_2 : zoneAndClear rec2 20 6 = true := by decide +kernel
theorem settled_2 : (cleanNode (-49, -28)).Settled (.reasons (fun _ => ⟨rec2.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec2 20 6 = (-49, -28) := by decide
  rw [← hp]
  exact clean_node_settled one_2 zone_2 (by decide)

def rec5 : Grid.Record := ⟨70, 52, 87, ⟨19447, 6, 3⟩⟩
theorem one_5 : Grid.one rec5 36 37 = true := by decide +kernel
theorem zone_5 : zoneAndClear rec5 36 37 = true := by decide +kernel
theorem settled_5 : (cleanNode (-34, -15)).Settled (.reasons (fun _ => ⟨rec5.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec5 36 37 = (-34, -15) := by decide
  rw [← hp]
  exact clean_node_settled one_5 zone_5 (by decide)

def rec6 : Grid.Record := ⟨81, 51, 60, ⟨27546, 46, 0⟩⟩
theorem one_6 : Grid.one rec6 35 23 = true := by decide +kernel
theorem zone_6 : zoneAndClear rec6 35 23 = true := by decide +kernel
theorem settled_6 : (cleanNode (-46, -28)).Settled (.reasons (fun _ => ⟨rec6.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec6 35 23 = (-46, -28) := by decide
  rw [← hp]
  exact clean_node_settled one_6 zone_6 (by decide)

def rec10 : Grid.Record := ⟨44, 23, 47, ⟨10962, 29, 3⟩⟩
theorem one_10 : Grid.one rec10 11 16 = true := by decide +kernel
theorem zone_10 : zoneAndClear rec10 11 16 = true := by decide +kernel
theorem settled_10 : (cleanNode (-33, -7)).Settled (.reasons (fun _ => ⟨rec10.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec10 11 16 = (-33, -7) := by decide
  rw [← hp]
  exact clean_node_settled one_10 zone_10 (by decide)

def rec12 : Grid.Record := ⟨60, 66, 48, ⟨15986, 56, 2⟩⟩
theorem one_12 : Grid.one rec12 16 50 = true := by decide +kernel
theorem zone_12 : zoneAndClear rec12 16 50 = true := by decide +kernel
theorem settled_12 : (cleanNode (-44, -16)).Settled (.reasons (fun _ => ⟨rec12.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec12 16 50 = (-44, -16) := by decide
  rw [← hp]
  exact clean_node_settled one_12 zone_12 (by decide)

def rec13 : Grid.Record := ⟨46, 25, 55, ⟨11259, 6, 3⟩⟩
theorem one_13 : Grid.one rec13 12 17 = true := by decide +kernel
theorem zone_13 : zoneAndClear rec13 12 17 = true := by decide +kernel
theorem settled_13 : (cleanNode (-34, -8)).Settled (.reasons (fun _ => ⟨rec13.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec13 12 17 = (-34, -8) := by decide
  rw [← hp]
  exact clean_node_settled one_13 zone_13 (by decide)

def rec21 : Grid.Record := ⟨66, 47, 50, ⟨18512, 28, 0⟩⟩
theorem one_21 : Grid.one rec21 10 13 = true := by decide +kernel
theorem zone_21 : zoneAndClear rec21 10 13 = true := by decide +kernel
theorem settled_21 : (cleanNode (-56, -34)).Settled (.reasons (fun _ => ⟨rec21.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec21 10 13 = (-56, -34) := by decide
  rw [← hp]
  exact clean_node_settled one_21 zone_21 (by decide)

end Cert1.Rays2
