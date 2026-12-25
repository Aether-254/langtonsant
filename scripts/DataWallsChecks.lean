import DataWalls
open DataWalls WallMemory

#check @west_walls
#check @west_injective
#check @east_walls
#check @east_injective
#check @copying_memory
#check @every_period
#check @no_translate
#check @Fam.family
#check @Fam.finite_pass
#check @Fam.periodic_turns
#check @wall_W16
#print axioms west_walls
#print axioms west_injective
#print axioms east_walls
#print axioms east_injective
#print axioms copying_memory
#print axioms every_period
#print axioms no_translate
#print axioms Fam.finite_pass
#print axioms pieces
#print axioms wall_E4
#print axioms wall_L20a
#print axioms wall_L20b
#print axioms wall_W16
#print axioms wall_W24
#print axioms wall_V
#print axioms wall_E40
#print axioms wall_E44
#print axioms wall_W48
#print axioms wall_W48b
#print axioms wall_E48
#print axioms wall_E48b
#print axioms pair_28_44
#print axioms pair_32_64

/-- the finite check `Ok.hchk` as a program -/
def passes (F : Fam) : Bool := (Fam.bits (F.p + (F.q + 1))).all fun l =>
  (List.range (F.w (F.win l 0)).toNat).all fun u => (List.range F.h.toNat).all fun v => F.chk l u v

-- Controls: the check accepts the families and rejects small changes of them.
example : passes west = true := by decide +kernel
example : passes east = true := by decide +kernel
example : passes { west with ex := false } = false := by decide +kernel  -- pieces not exchanged
example : passes { east with ex := true } = false := by decide +kernel   -- pieces exchanged
example : passes { west with t := 0 } = false := by decide +kernel       -- wrong shift along the wall
example : passes { east with t := 0 } = false := by decide +kernel
example : passes { fW16 with t := 0 } = false := by decide +kernel
example : passes { fE48 with t := 0 } = false := by decide +kernel
