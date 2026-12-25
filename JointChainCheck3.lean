import JointChainData3
import JointChainCheck2 -- only to build one after the other
/- Generated: kernel checks of every lap, 3 pairs of joints. -/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace JointChain.P3
open JointChain
theorem lap0 : Good F M L0 (24, 0, 0, 1) (26, 2, 0, 1) B0 41680 0 B1 42258 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap1 : Good F M L1 (26, 2, 0, 1) (28, 4, 0, 1) B1 42258 0 B2 42836 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap2 : Good F M L2 (28, 4, 0, 1) (30, 6, 0, 1) B2 42836 0 B3 43414 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap3 : Good F M L3 (30, 6, 0, 1) (32, 8, 0, 1) B3 43414 0 B4 43992 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap4 : Good F M L4 (32, 8, 0, 1) (34, 10, 0, 1) B4 43992 0 B5 44570 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap5 : Good F M L5 (34, 10, 0, 1) (36, 12, 0, 1) B5 44570 0 B6 45148 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap6 : Good F M L6 (36, 12, 0, 1) (38, 14, 0, 1) B6 45148 0 B7 45726 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap7 : Good F M L7 (38, 14, 0, 1) (40, 16, 0, 1) B7 45726 0 B8 46304 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap8 : Good F M L8 (40, 16, 0, 1) (42, 18, 0, 1) B8 46304 0 B9 46882 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap9 : Good F M L9 (42, 18, 0, 1) (44, 20, 0, 1) B9 46882 0 B10 47460 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap10 : Good F M L10 (44, 20, 0, 1) (46, 22, 0, 1) B10 47460 0 B11 48038 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap11 : Good F M L11 (46, 22, 0, 1) (48, 24, 0, 1) B11 48038 0 B12 48616 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap12 : Good F M L12 (48, 24, 0, 1) (50, 26, 0, 1) B12 48616 0 B13 49194 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap13 : Good F M L13 (50, 26, 0, 1) (52, 28, 0, 1) B13 49194 0 B14 49772 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap14 : Good F M L14 (52, 28, 0, 1) (54, 30, 0, 1) B14 49772 0 B15 50350 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap15 : Good F M L15 (54, 30, 0, 1) (56, 32, 0, 1) B15 50350 0 B16 50928 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap16 : Good F M L16 (56, 32, 0, 1) (58, 34, 0, 1) B16 50928 0 B17 51506 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap17 : Good F M L17 (58, 34, 0, 1) (60, 36, 0, 1) B17 51506 0 B18 52084 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap18 : Good F M L18 (60, 36, 0, 1) (62, 38, 0, 1) B18 52084 0 B19 52662 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap19 : Good F M L19 (62, 38, 0, 1) (64, 40, 0, 1) B19 52662 0 B20 53240 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap20 : Good F M L20 (64, 40, 0, 1) (66, 42, 0, 1) B20 53240 0 B21 53818 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap21 : Good F M L21 (66, 42, 0, 1) (68, 44, 0, 1) B21 53818 0 B22 54396 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap22 : Good F M L22 (68, 44, 0, 1) (70, 46, 0, 1) B22 54396 0 B23 54974 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap23 : Good F M L23 (70, 46, 0, 1) (72, 48, 0, 1) B23 54974 0 B24 55552 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap24 : Good F M L24 (72, 48, 0, 1) (74, 50, 0, 1) B24 55552 0 B25 56130 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap25 : Good F M L25 (74, 50, 0, 1) (76, 52, 0, 1) B25 56130 0 B26 56708 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap26 : Good F M L26 (76, 52, 0, 1) (78, 54, 0, 1) B26 56708 0 B27 57286 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap27 : Good F M L27 (78, 54, 0, 1) (80, 56, 0, 1) B27 57286 0 B28 57864 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap28 : Good F M L28 (80, 56, 0, 1) (82, 58, 0, 1) B28 57864 0 B29 58442 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap29 : Good F M L29 (82, 58, 0, 1) (84, 60, 0, 1) B29 58442 0 B30 59020 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap30 : Good F M L30 (84, 60, 0, 1) (86, 62, 0, 1) B30 59020 0 B31 59598 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lap31 : Good F M L31 (86, 62, 0, 1) (88, 64, 0, 1) B31 59598 0 B32 60176 0 :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- the pieces of all 32 laps -/
def all : List It := L0 ++ (L1 ++ (L2 ++ (L3 ++ (L4 ++ (L5 ++ (L6 ++ (L7 ++ (L8 ++ (L9 ++ (L10 ++ (L11 ++ (L12 ++ (L13 ++ (L14 ++ (L15 ++ (L16 ++ (L17 ++ (L18 ++ (L19 ++ (L20 ++ (L21 ++ (L22 ++ (L23 ++ (L24 ++ (L25 ++ (L26 ++ (L27 ++ (L28 ++ (L29 ++ (L30 ++ (L31)))))))))))))))))))))))))))))))
theorem good : Good F M all (24, 0, 0, 1) (88, 64, 0, 1) B0 41680 0 B32 60176 0 :=
  lap0.append (lap1.append (lap2.append (lap3.append (lap4.append (lap5.append (lap6.append (lap7.append (lap8.append (lap9.append (lap10.append (lap11.append (lap12.append (lap13.append (lap14.append (lap15.append (lap16.append (lap17.append (lap18.append (lap19.append (lap20.append (lap21.append (lap22.append (lap23.append (lap24.append (lap25.append (lap26.append (lap27.append (lap28.append (lap29.append (lap30.append lap31))))))))))))))))))))))))))))))
end JointChain.P3
