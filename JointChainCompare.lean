import JointChainCheck3 -- only to build one after the other
import JointChainData0
import JointChainData1
import JointChainData2
import JointChainData3
/-
The finite comparisons between the board after a block of laps and the first board of the next family,
one theorem for 26 columns. See `JointChainNext`. Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace JointChain
def KA : Par := ⟨16, 8, 32, 0, 16⟩
def KB : Par := ⟨16, 8, 32, 16, 0⟩
def KC : Par := ⟨2, 1, 4, 2, 0⟩
def cmp (D N D' N' : Nat) (hp : Bool) (ly : Int → Int) (F' : Fam) (K0 : Par) (s : Int) (i : Nat) : Bool :=
  strip D N D' N' hp ly (fun a => GX F' K0 (a + s)) (fun b => GY F' K0 (b + s)) i
theorem c33_0 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 0 = true := by decide +kernel
theorem c33_1 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 1 = true := by decide +kernel
theorem c33_2 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 2 = true := by decide +kernel
theorem c33_3 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 3 = true := by decide +kernel
theorem c33_4 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 4 = true := by decide +kernel
theorem c33_5 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 5 = true := by decide +kernel
theorem c33_6 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 6 = true := by decide +kernel
theorem c33_7 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 7 = true := by decide +kernel
theorem c33_8 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 8 = true := by decide +kernel
theorem c33_9 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 9 = true := by decide +kernel
theorem c33_10 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 10 = true := by decide +kernel
theorem c33_11 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 11 = true := by decide +kernel
theorem c33_12 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 12 = true := by decide +kernel
theorem c33_13 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 13 = true := by decide +kernel
theorem c33_14 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 14 = true := by decide +kernel
theorem c33_15 : cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 15 = true := by decide +kernel
theorem c33 : ∀ i, i < 16 → cmp P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64 i = true
  | 0, _ => c33_0
  | 1, _ => c33_1
  | 2, _ => c33_2
  | 3, _ => c33_3
  | 4, _ => c33_4
  | 5, _ => c33_5
  | 6, _ => c33_6
  | 7, _ => c33_7
  | 8, _ => c33_8
  | 9, _ => c33_9
  | 10, _ => c33_10
  | 11, _ => c33_11
  | 12, _ => c33_12
  | 13, _ => c33_13
  | 14, _ => c33_14
  | 15, _ => c33_15
  | n + 16, h => absurd h (by omega)
theorem c32_0 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 0 = true := by decide +kernel
theorem c32_1 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 1 = true := by decide +kernel
theorem c32_2 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 2 = true := by decide +kernel
theorem c32_3 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 3 = true := by decide +kernel
theorem c32_4 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 4 = true := by decide +kernel
theorem c32_5 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 5 = true := by decide +kernel
theorem c32_6 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 6 = true := by decide +kernel
theorem c32_7 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 7 = true := by decide +kernel
theorem c32_8 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 8 = true := by decide +kernel
theorem c32_9 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 9 = true := by decide +kernel
theorem c32_10 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 10 = true := by decide +kernel
theorem c32_11 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 11 = true := by decide +kernel
theorem c32_12 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 12 = true := by decide +kernel
theorem c32_13 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 13 = true := by decide +kernel
theorem c32_14 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 14 = true := by decide +kernel
theorem c32_15 : cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 15 = true := by decide +kernel
theorem c32 : ∀ i, i < 16 → cmp P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64 i = true
  | 0, _ => c32_0
  | 1, _ => c32_1
  | 2, _ => c32_2
  | 3, _ => c32_3
  | 4, _ => c32_4
  | 5, _ => c32_5
  | 6, _ => c32_6
  | 7, _ => c32_7
  | 8, _ => c32_8
  | 9, _ => c32_9
  | 10, _ => c32_10
  | 11, _ => c32_11
  | 12, _ => c32_12
  | 13, _ => c32_13
  | 14, _ => c32_14
  | 15, _ => c32_15
  | n + 16, h => absurd h (by omega)
theorem c21_0 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 0 = true := by decide +kernel
theorem c21_1 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 1 = true := by decide +kernel
theorem c21_2 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 2 = true := by decide +kernel
theorem c21_3 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 3 = true := by decide +kernel
theorem c21_4 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 4 = true := by decide +kernel
theorem c21_5 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 5 = true := by decide +kernel
theorem c21_6 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 6 = true := by decide +kernel
theorem c21_7 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 7 = true := by decide +kernel
theorem c21_8 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 8 = true := by decide +kernel
theorem c21_9 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 9 = true := by decide +kernel
theorem c21_10 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 10 = true := by decide +kernel
theorem c21_11 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 11 = true := by decide +kernel
theorem c21_12 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 12 = true := by decide +kernel
theorem c21_13 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 13 = true := by decide +kernel
theorem c21_14 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 14 = true := by decide +kernel
theorem c21_15 : cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 15 = true := by decide +kernel
theorem c21 : ∀ i, i < 16 → cmp P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64 i = true
  | 0, _ => c21_0
  | 1, _ => c21_1
  | 2, _ => c21_2
  | 3, _ => c21_3
  | 4, _ => c21_4
  | 5, _ => c21_5
  | 6, _ => c21_6
  | 7, _ => c21_7
  | 8, _ => c21_8
  | 9, _ => c21_9
  | 10, _ => c21_10
  | 11, _ => c21_11
  | 12, _ => c21_12
  | 13, _ => c21_13
  | 14, _ => c21_14
  | 15, _ => c21_15
  | n + 16, h => absurd h (by omega)
theorem c10_0 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 0 = true := by decide +kernel
theorem c10_1 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 1 = true := by decide +kernel
theorem c10_2 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 2 = true := by decide +kernel
theorem c10_3 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 3 = true := by decide +kernel
theorem c10_4 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 4 = true := by decide +kernel
theorem c10_5 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 5 = true := by decide +kernel
theorem c10_6 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 6 = true := by decide +kernel
theorem c10_7 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 7 = true := by decide +kernel
theorem c10_8 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 8 = true := by decide +kernel
theorem c10_9 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 9 = true := by decide +kernel
theorem c10_10 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 10 = true := by decide +kernel
theorem c10_11 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 11 = true := by decide +kernel
theorem c10_12 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 12 = true := by decide +kernel
theorem c10_13 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 13 = true := by decide +kernel
theorem c10_14 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 14 = true := by decide +kernel
theorem c10_15 : cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 15 = true := by decide +kernel
theorem c10 : ∀ i, i < 16 → cmp P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64 i = true
  | 0, _ => c10_0
  | 1, _ => c10_1
  | 2, _ => c10_2
  | 3, _ => c10_3
  | 4, _ => c10_4
  | 5, _ => c10_5
  | 6, _ => c10_6
  | 7, _ => c10_7
  | 8, _ => c10_8
  | 9, _ => c10_9
  | 10, _ => c10_10
  | 11, _ => c10_11
  | 12, _ => c10_12
  | 13, _ => c10_13
  | 14, _ => c10_14
  | 15, _ => c10_15
  | n + 16, h => absurd h (by omega)
theorem c00_0 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 0 = true := by decide +kernel
theorem c00_1 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 1 = true := by decide +kernel
theorem c00_2 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 2 = true := by decide +kernel
theorem c00_3 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 3 = true := by decide +kernel
theorem c00_4 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 4 = true := by decide +kernel
theorem c00_5 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 5 = true := by decide +kernel
theorem c00_6 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 6 = true := by decide +kernel
theorem c00_7 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 7 = true := by decide +kernel
theorem c00_8 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 8 = true := by decide +kernel
theorem c00_9 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 9 = true := by decide +kernel
theorem c00_10 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 10 = true := by decide +kernel
theorem c00_11 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 11 = true := by decide +kernel
theorem c00_12 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 12 = true := by decide +kernel
theorem c00_13 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 13 = true := by decide +kernel
theorem c00_14 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 14 = true := by decide +kernel
theorem c00_15 : cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 15 = true := by decide +kernel
theorem c00 : ∀ i, i < 16 → cmp P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8 i = true
  | 0, _ => c00_0
  | 1, _ => c00_1
  | 2, _ => c00_2
  | 3, _ => c00_3
  | 4, _ => c00_4
  | 5, _ => c00_5
  | 6, _ => c00_6
  | 7, _ => c00_7
  | 8, _ => c00_8
  | 9, _ => c00_9
  | 10, _ => c00_10
  | 11, _ => c00_11
  | 12, _ => c00_12
  | 13, _ => c00_13
  | 14, _ => c00_14
  | 15, _ => c00_15
  | n + 16, h => absurd h (by omega)
end JointChain
