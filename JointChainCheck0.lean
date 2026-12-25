import JointChainData0
/- Generated: kernel checks of every lap, 0 pairs of joints. -/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace JointChain.P0
open JointChain
theorem lap0 : Good F M L0 (24, 0, 0, 1) (26, 2, 0, 1) B0 41680 0 B1 42258 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap1 : Good F M L1 (26, 2, 0, 1) (28, 4, 0, 1) B1 42258 0 B2 42836 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap2 : Good F M L2 (28, 4, 0, 1) (30, 6, 0, 1) B2 42836 0 B3 43414 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap3 : Good F M L3 (30, 6, 0, 1) (32, 8, 0, 1) B3 43414 0 B4 43992 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- the pieces of all 4 laps -/
def all : List It := L0 ++ (L1 ++ (L2 ++ (L3)))
theorem good : Good F M all (24, 0, 0, 1) (32, 8, 0, 1) B0 41680 0 B4 43992 0 :=
  lap0.append (lap1.append (lap2.append lap3))
end JointChain.P0
