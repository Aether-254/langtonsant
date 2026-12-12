import SevenMachine

/-! Kernel check of the seven-entry transfer. Each shard admits all starts
through cost four; on the first larger merge its residue selects exactly
one obligation. -/
namespace LangtonsAnt.FreshPieces.Seven

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000

private theorem ok0 : check 0 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok1 : check 1 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok2 : check 2 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok3 : check 3 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok4 : check 4 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok5 : check 5 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok6 : check 6 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok7 : check 7 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok8 : check 8 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok9 : check 9 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok10 : check 10 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok11 : check 11 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok12 : check 12 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok13 : check 13 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok14 : check 14 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok15 : check 15 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok16 : check 16 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok17 : check 17 201 1 0 (0,0) .east = true := by decide +kernel
private theorem ok18 : check 18 201 1 0 (0,0) .east = true := by decide +kernel

theorem checked : Passes 201 1 0 (0,0) .east := by
  rw [Passes,ite_eq_left (by decide : 1<5)]
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18

#print axioms checked
end LangtonsAnt.FreshPieces.Seven
