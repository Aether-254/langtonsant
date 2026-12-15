import JettySplit
import JettyTrace
import JettyPilot

/-!
# Budget three: complete exit bound and sharp witnesses

All tickets, the branch coverage above them and the realizing
trajectories below the deadlines are checked by the Lean kernel.
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private def root0 : Ticket :=
  ⟨881,167,.south,0xc0000780007e0003e000060000000000000000000000000,0xc0000280004400038000060000000000000000000000000,1⟩
private theorem shard0 : Proven root0 := by
  exact certify (p:=root0) empty (by decide +kernel)

private def root1 : Ticket :=
  ⟨899,144,.south,0x180000e0000e000060000000000000000000000000,0x180000400008000060000000000000000000000000,2⟩
private theorem shard1 : Proven root1 := by
  exact certify (p:=root1) (attach shard0 empty) (by decide +kernel)

private def root2 : Ticket :=
  ⟨852,204,.west,0x600007c0007c0007e0003e0001e0000000000000000000000000,0x40000740004000040000200001e0000000000000000000000000,1⟩
private theorem shard2 : Proven root2 := by
  exact certify (p:=root2) empty (by decide +kernel)

private def root3 : Ticket :=
  ⟨885,125,.south,0xc0000c0003e0001e0001e0000000000000000000000000,0xc0000800038000080001e0000000000000000000000000,1⟩
private theorem shard3 : Proven root3 := by
  exact certify (p:=root3) (attach shard2 empty) (by decide +kernel)

private def root4 : Ticket :=
  ⟨901,163,.north,0xe0000e000060000000000000000000000000,0x400008000060000000000000000000000000,2⟩
private theorem shard4 : Proven root4 := by
  exact certify (p:=root4) (attach shard1 (attach shard3 empty)) (by decide +kernel)

private def root5 : Ticket :=
  ⟨901,125,.south,0x3e0001e0001e0000000000000000000000000,0x3e0000a0001e0000000000000000000000000,1⟩
private theorem shard5 : Proven root5 := by
  exact certify (p:=root5) empty (by decide +kernel)

private def root6 : Ticket :=
  ⟨911,142,.north,0x200006000060000000000000000000000000,0x200002000060000000000000000000000000,2⟩
private theorem shard6 : Proven root6 := by
  exact certify (p:=root6) (attach shard4 (attach shard5 empty)) (by decide +kernel)

private def root7 : Ticket :=
  ⟨916,162,.east,0x20000200000000000000000000000000000000000,0x20000000000000000000000000000000000000000,2⟩
private theorem shard7 : Proven root7 := by
  exact certify (p:=root7) empty (by decide +kernel)

private def root8 : Ticket :=
  ⟨918,141,.east,0x0,0x0,3⟩
private theorem shard8 : Proven root8 := by
  exact certify (p:=root8) (attach shard6 (attach shard7 empty)) (by decide +kernel)

theorem three : check 918 141 .east 0 0 3=true := shard8

theorem realize :
    follow 2 141 .east (pack [])=true ∧
    follow 38 141 .east (pack [121])=true ∧
    follow 106 141 .east (pack [121,163])=true ∧
    follow 918 141 .east (pack [121,163,204])=true := by
  decide +kernel

#print axioms three
#print axioms realize
end LangtonsAnt.Pigment.Jetty
