import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Walks15
open AntSurgery AntSurgery.Grid Cert1

def e0 : Square × Grid.Record × Nat × Nat := ((0, 1), ⟨7, 17, 20, ⟨1322, 6, 2⟩⟩, 7, 18)
theorem v0 : e0.2.1.finish.Valid [e0.1] := by
  have hp : placed e0.2.1 e0.2.2.1 e0.2.2.2 = e0.1 := by decide
  rw [← hp]; exact Grid.one_sound e0.2.1 e0.2.2.1 e0.2.2.2 (by decide +kernel)
def e1 : Square × Grid.Record × Nat × Nat := ((2, 6), ⟨16, 17, 17, ⟨2327, 6, 3⟩⟩, 18, 23)
theorem v1 : e1.2.1.finish.Valid [e1.1] := by
  have hp : placed e1.2.1 e1.2.2.1 e1.2.2.2 = e1.1 := by decide
  rw [← hp]; exact Grid.one_sound e1.2.1 e1.2.2.1 e1.2.2.2 (by decide +kernel)
def e2 : Square × Grid.Record × Nat × Nat := ((5, 7), ⟨7, 7, 24, ⟨3542, 6, 0⟩⟩, 12, 14)
theorem v2 : e2.2.1.finish.Valid [e2.1] := by
  have hp : placed e2.2.1 e2.2.2.1 e2.2.2.2 = e2.1 := by decide
  rw [← hp]; exact Grid.one_sound e2.2.1 e2.2.2.1 e2.2.2.2 (by decide +kernel)
def e3 : Square × Grid.Record × Nat × Nat := ((4, 7), ⟨9, 7, 16, ⟨2690, 6, 0⟩⟩, 13, 14)
theorem v3 : e3.2.1.finish.Valid [e3.1] := by
  have hp : placed e3.2.1 e3.2.2.1 e3.2.2.2 = e3.1 := by decide
  rw [← hp]; exact Grid.one_sound e3.2.1 e3.2.2.1 e3.2.2.2 (by decide +kernel)
def e4 : Square × Grid.Record × Nat × Nat := ((0, 7), ⟨28, 47, 46, ⟨18120, 56, 2⟩⟩, 28, 54)
theorem v4 : e4.2.1.finish.Valid [e4.1] := by
  have hp : placed e4.2.1 e4.2.2.1 e4.2.2.2 = e4.1 := by decide
  rw [← hp]; exact Grid.one_sound e4.2.1 e4.2.2.1 e4.2.2.2 (by decide +kernel)
def e5 : Square × Grid.Record × Nat × Nat := ((7, -2), ⟨17, 8, 18, ⟨1722, 6, 0⟩⟩, 24, 6)
theorem v5 : e5.2.1.finish.Valid [e5.1] := by
  have hp : placed e5.2.1 e5.2.2.1 e5.2.2.2 = e5.1 := by decide
  rw [← hp]; exact Grid.one_sound e5.2.1 e5.2.2.1 e5.2.2.2 (by decide +kernel)
def e6 : Square × Grid.Record × Nat × Nat := ((16, 10), ⟨12, 11, 47, ⟨6661, 56, 1⟩⟩, 28, 21)
theorem v6 : e6.2.1.finish.Valid [e6.1] := by
  have hp : placed e6.2.1 e6.2.2.1 e6.2.2.2 = e6.1 := by decide
  rw [← hp]; exact Grid.one_sound e6.2.1 e6.2.2.1 e6.2.2.2 (by decide +kernel)
def e7 : Square × Grid.Record × Nat × Nat := ((13, 11), ⟨24, 11, 19, ⟨3987, 6, 3⟩⟩, 37, 22)
theorem v7 : e7.2.1.finish.Valid [e7.1] := by
  have hp : placed e7.2.1 e7.2.2.1 e7.2.2.2 = e7.1 := by decide
  rw [← hp]; exact Grid.one_sound e7.2.1 e7.2.2.1 e7.2.2.2 (by decide +kernel)
def e8 : Square × Grid.Record × Nat × Nat := ((8, 13), ⟨9, 10, 53, ⟨4783, 6, 1⟩⟩, 17, 23)
theorem v8 : e8.2.1.finish.Valid [e8.1] := by
  have hp : placed e8.2.1 e8.2.2.1 e8.2.2.2 = e8.1 := by decide
  rw [← hp]; exact Grid.one_sound e8.2.1 e8.2.2.1 e8.2.2.2 (by decide +kernel)
def e9 : Square × Grid.Record × Nat × Nat := ((16, 7), ⟨23, 10, 30, ⟨6006, 26, 0⟩⟩, 39, 17)
theorem v9 : e9.2.1.finish.Valid [e9.1] := by
  have hp : placed e9.2.1 e9.2.2.1 e9.2.2.2 = e9.1 := by decide
  rw [← hp]; exact Grid.one_sound e9.2.1 e9.2.2.1 e9.2.2.2 (by decide +kernel)
def e10 : Square × Grid.Record × Nat × Nat := ((17, 9), ⟨9, 9, 18, ⟨4972, 56, 0⟩⟩, 26, 18)
theorem v10 : e10.2.1.finish.Valid [e10.1] := by
  have hp : placed e10.2.1 e10.2.2.1 e10.2.2.2 = e10.1 := by decide
  rw [← hp]; exact Grid.one_sound e10.2.1 e10.2.2.1 e10.2.2.2 (by decide +kernel)
def e11 : Square × Grid.Record × Nat × Nat := ((8, 14), ⟨24, 23, 52, ⟨16800, 6, 0⟩⟩, 32, 37)
theorem v11 : e11.2.1.finish.Valid [e11.1] := by
  have hp : placed e11.2.1 e11.2.2.1 e11.2.2.2 = e11.1 := by decide
  rw [← hp]; exact Grid.one_sound e11.2.1 e11.2.2.1 e11.2.2.2 (by decide +kernel)
def e12 : Square × Grid.Record × Nat × Nat := ((2, 15), ⟨18, 18, 40, ⟨9526, 46, 2⟩⟩, 20, 33)
theorem v12 : e12.2.1.finish.Valid [e12.1] := by
  have hp : placed e12.2.1 e12.2.2.1 e12.2.2.2 = e12.1 := by decide
  rw [← hp]; exact Grid.one_sound e12.2.1 e12.2.2.1 e12.2.2.2 (by decide +kernel)
def e13 : Square × Grid.Record × Nat × Nat := ((6, -8), ⟨28, 18, 21, ⟨10001, 56, 3⟩⟩, 34, 10)
theorem v13 : e13.2.1.finish.Valid [e13.1] := by
  have hp : placed e13.2.1 e13.2.2.1 e13.2.2.2 = e13.1 := by decide
  rw [← hp]; exact Grid.one_sound e13.2.1 e13.2.2.1 e13.2.2.2 (by decide +kernel)
def e14 : Square × Grid.Record × Nat × Nat := ((11, -10), ⟨13, 29, 42, ⟨8150, 6, 2⟩⟩, 24, 19)
theorem v14 : e14.2.1.finish.Valid [e14.1] := by
  have hp : placed e14.2.1 e14.2.2.1 e14.2.2.2 = e14.1 := by decide
  rw [← hp]; exact Grid.one_sound e14.2.1 e14.2.2.1 e14.2.2.2 (by decide +kernel)
def e15 : Square × Grid.Record × Nat × Nat := ((15, -12), ⟨9, 35, 23, ⟨9363, 6, 3⟩⟩, 24, 23)
theorem v15 : e15.2.1.finish.Valid [e15.1] := by
  have hp : placed e15.2.1 e15.2.2.1 e15.2.2.2 = e15.1 := by decide
  rw [← hp]; exact Grid.one_sound e15.2.1 e15.2.2.1 e15.2.2.2 (by decide +kernel)
def e16 : Square × Grid.Record × Nat × Nat := ((16, -8), ⟨28, 20, 21, ⟨10089, 56, 3⟩⟩, 44, 12)
theorem v16 : e16.2.1.finish.Valid [e16.1] := by
  have hp : placed e16.2.1 e16.2.2.1 e16.2.2.2 = e16.1 := by decide
  rw [← hp]; exact Grid.one_sound e16.2.1 e16.2.2.1 e16.2.2.2 (by decide +kernel)
def e17 : Square × Grid.Record × Nat × Nat := ((21, -9), ⟨28, 21, 21, ⟨13481, 56, 3⟩⟩, 49, 12)
theorem v17 : e17.2.1.finish.Valid [e17.1] := by
  have hp : placed e17.2.1 e17.2.2.1 e17.2.2.2 = e17.1 := by decide
  rw [← hp]; exact Grid.one_sound e17.2.1 e17.2.2.1 e17.2.2.2 (by decide +kernel)
def e18 : Square × Grid.Record × Nat × Nat := ((24, -10), ⟨9, 18, 35, ⟨5801, 46, 1⟩⟩, 33, 8)
theorem v18 : e18.2.1.finish.Valid [e18.1] := by
  have hp : placed e18.2.1 e18.2.2.1 e18.2.2.2 = e18.1 := by decide
  rw [← hp]; exact Grid.one_sound e18.2.1 e18.2.2.1 e18.2.2.2 (by decide +kernel)
def e19 : Square × Grid.Record × Nat × Nat := ((-8, 4), ⟨15, 23, 43, ⟨8911, 6, 1⟩⟩, 7, 27)
theorem v19 : e19.2.1.finish.Valid [e19.1] := by
  have hp : placed e19.2.1 e19.2.2.1 e19.2.2.2 = e19.1 := by decide
  rw [← hp]; exact Grid.one_sound e19.2.1 e19.2.2.1 e19.2.2.2 (by decide +kernel)
def e20 : Square × Grid.Record × Nat × Nat := ((-11, 4), ⟨20, 32, 49, ⟨15313, 6, 1⟩⟩, 9, 36)
theorem v20 : e20.2.1.finish.Valid [e20.1] := by
  have hp : placed e20.2.1 e20.2.2.1 e20.2.2.2 = e20.1 := by decide
  rw [← hp]; exact Grid.one_sound e20.2.1 e20.2.2.1 e20.2.2.2 (by decide +kernel)
def e21 : Square × Grid.Record × Nat × Nat := ((-12, 11), ⟨32, 18, 46, ⟨7356, 6, 0⟩⟩, 20, 29)
theorem v21 : e21.2.1.finish.Valid [e21.1] := by
  have hp : placed e21.2.1 e21.2.2.1 e21.2.2.2 = e21.1 := by decide
  rw [← hp]; exact Grid.one_sound e21.2.1 e21.2.2.1 e21.2.2.2 (by decide +kernel)
def e22 : Square × Grid.Record × Nat × Nat := ((-8, 13), ⟨17, 35, 21, ⟨10401, 56, 3⟩⟩, 9, 48)
theorem v22 : e22.2.1.finish.Valid [e22.1] := by
  have hp : placed e22.2.1 e22.2.2.1 e22.2.2.2 = e22.1 := by decide
  rw [← hp]; exact Grid.one_sound e22.2.1 e22.2.2.1 e22.2.2.2 (by decide +kernel)
def e23 : Square × Grid.Record × Nat × Nat := ((0, 19), ⟨23, 18, 30, ⟨7722, 26, 0⟩⟩, 23, 37)
theorem v23 : e23.2.1.finish.Valid [e23.1] := by
  have hp : placed e23.2.1 e23.2.2.1 e23.2.2.2 = e23.1 := by decide
  rw [← hp]; exact Grid.one_sound e23.2.1 e23.2.2.1 e23.2.2.2 (by decide +kernel)
def e24 : Square × Grid.Record × Nat × Nat := ((-3, 16), ⟨28, 18, 21, ⟨8633, 56, 3⟩⟩, 25, 34)
theorem v24 : e24.2.1.finish.Valid [e24.1] := by
  have hp : placed e24.2.1 e24.2.2.1 e24.2.2.2 = e24.1 := by decide
  rw [← hp]; exact Grid.one_sound e24.2.1 e24.2.2.1 e24.2.2.2 (by decide +kernel)
def e25 : Square × Grid.Record × Nat × Nat := ((-14, 8), ⟨38, 43, 27, ⟨25075, 6, 3⟩⟩, 24, 51)
theorem v25 : e25.2.1.finish.Valid [e25.1] := by
  have hp : placed e25.2.1 e25.2.2.1 e25.2.2.2 = e25.1 := by decide
  rw [← hp]; exact Grid.one_sound e25.2.1 e25.2.2.1 e25.2.2.2 (by decide +kernel)
def e26 : Square × Grid.Record × Nat × Nat := ((-4, 19), ⟨23, 23, 30, ⟨9910, 26, 0⟩⟩, 19, 42)
theorem v26 : e26.2.1.finish.Valid [e26.1] := by
  have hp : placed e26.2.1 e26.2.2.1 e26.2.2.2 = e26.1 := by decide
  rw [← hp]; exact Grid.one_sound e26.2.1 e26.2.2.1 e26.2.2.2 (by decide +kernel)
def e27 : Square × Grid.Record × Nat × Nat := ((-14, -5), ⟨30, 23, 23, ⟨10251, 46, 3⟩⟩, 16, 18)
theorem v27 : e27.2.1.finish.Valid [e27.1] := by
  have hp : placed e27.2.1 e27.2.2.1 e27.2.2.2 = e27.1 := by decide
  rw [← hp]; exact Grid.one_sound e27.2.1 e27.2.2.1 e27.2.2.2 (by decide +kernel)
def e28 : Square × Grid.Record × Nat × Nat := ((-1, -9), ⟨36, 24, 35, ⟨11279, 46, 3⟩⟩, 35, 15)
theorem v28 : e28.2.1.finish.Valid [e28.1] := by
  have hp : placed e28.2.1 e28.2.2.1 e28.2.2.2 = e28.1 := by decide
  rw [← hp]; exact Grid.one_sound e28.2.1 e28.2.2.1 e28.2.2.2 (by decide +kernel)
def e29 : Square × Grid.Record × Nat × Nat := ((26, 1), ⟨28, 25, 21, ⟨11861, 56, 3⟩⟩, 54, 26)
theorem v29 : e29.2.1.finish.Valid [e29.1] := by
  have hp : placed e29.2.1 e29.2.2.1 e29.2.2.2 = e29.1 := by decide
  rw [← hp]; exact Grid.one_sound e29.2.1 e29.2.2.1 e29.2.2.2 (by decide +kernel)
def e30 : Square × Grid.Record × Nat × Nat := ((25, 2), ⟨28, 23, 21, ⟨10157, 56, 3⟩⟩, 53, 25)
theorem v30 : e30.2.1.finish.Valid [e30.1] := by
  have hp : placed e30.2.1 e30.2.2.1 e30.2.2.2 = e30.1 := by decide
  rw [← hp]; exact Grid.one_sound e30.2.1 e30.2.2.1 e30.2.2.2 (by decide +kernel)
def e31 : Square × Grid.Record × Nat × Nat := ((22, 5), ⟨28, 23, 21, ⟨10125, 56, 3⟩⟩, 50, 28)
theorem v31 : e31.2.1.finish.Valid [e31.1] := by
  have hp : placed e31.2.1 e31.2.2.1 e31.2.2.2 = e31.1 := by decide
  rw [← hp]; exact Grid.one_sound e31.2.1 e31.2.2.1 e31.2.2.2 (by decide +kernel)
def e32 : Square × Grid.Record × Nat × Nat := ((10, 19), ⟨23, 23, 30, ⟨9734, 26, 0⟩⟩, 33, 42)
theorem v32 : e32.2.1.finish.Valid [e32.1] := by
  have hp : placed e32.2.1 e32.2.2.1 e32.2.2.2 = e32.1 := by decide
  rw [← hp]; exact Grid.one_sound e32.2.1 e32.2.2.1 e32.2.2.2 (by decide +kernel)
def e33 : Square × Grid.Record × Nat × Nat := ((11, 17), ⟨28, 23, 21, ⟨10145, 56, 3⟩⟩, 39, 40)
theorem v33 : e33.2.1.finish.Valid [e33.1] := by
  have hp : placed e33.2.1 e33.2.2.1 e33.2.2.2 = e33.1 := by decide
  rw [← hp]; exact Grid.one_sound e33.2.1 e33.2.2.1 e33.2.2.2 (by decide +kernel)
def e34 : Square × Grid.Record × Nat × Nat := ((14, 18), ⟨28, 23, 21, ⟨10133, 56, 3⟩⟩, 42, 41)
theorem v34 : e34.2.1.finish.Valid [e34.1] := by
  have hp : placed e34.2.1 e34.2.2.1 e34.2.2.2 = e34.1 := by decide
  rw [← hp]; exact Grid.one_sound e34.2.1 e34.2.2.1 e34.2.2.2 (by decide +kernel)
def e35 : Square × Grid.Record × Nat × Nat := ((13, 19), ⟨28, 23, 21, ⟨10189, 56, 3⟩⟩, 41, 42)
theorem v35 : e35.2.1.finish.Valid [e35.1] := by
  have hp : placed e35.2.1 e35.2.2.1 e35.2.2.2 = e35.1 := by decide
  rw [← hp]; exact Grid.one_sound e35.2.1 e35.2.2.1 e35.2.2.2 (by decide +kernel)
def e36 : Square × Grid.Record × Nat × Nat := ((-11, 15), ⟨27, 39, 29, ⟨13941, 56, 3⟩⟩, 16, 54)
theorem v36 : e36.2.1.finish.Valid [e36.1] := by
  have hp : placed e36.2.1 e36.2.2.1 e36.2.2.2 = e36.1 := by decide
  rw [← hp]; exact Grid.one_sound e36.2.1 e36.2.2.1 e36.2.2.2 (by decide +kernel)
def e37 : Square × Grid.Record × Nat × Nat := ((-16, 14), ⟨56, 35, 75, ⟨23395, 6, 3⟩⟩, 40, 49)
theorem v37 : e37.2.1.finish.Valid [e37.1] := by
  have hp : placed e37.2.1 e37.2.2.1 e37.2.2.2 = e37.1 := by decide
  rw [← hp]; exact Grid.one_sound e37.2.1 e37.2.2.1 e37.2.2.2 (by decide +kernel)
def e38 : Square × Grid.Record × Nat × Nat := ((-15, 10), ⟨25, 23, 46, ⟨10578, 6, 0⟩⟩, 10, 33)
theorem v38 : e38.2.1.finish.Valid [e38.1] := by
  have hp : placed e38.2.1 e38.2.2.1 e38.2.2.2 = e38.1 := by decide
  rw [← hp]; exact Grid.one_sound e38.2.1 e38.2.2.1 e38.2.2.2 (by decide +kernel)
def e39 : Square × Grid.Record × Nat × Nat := ((-19, 13), ⟨34, 24, 33, ⟨22111, 6, 3⟩⟩, 15, 37)
theorem v39 : e39.2.1.finish.Valid [e39.1] := by
  have hp : placed e39.2.1 e39.2.2.1 e39.2.2.2 = e39.1 := by decide
  rw [← hp]; exact Grid.one_sound e39.2.1 e39.2.2.1 e39.2.2.2 (by decide +kernel)
def e40 : Square × Grid.Record × Nat × Nat := ((-27, -3), ⟨31, 45, 48, ⟨12424, 56, 2⟩⟩, 4, 42)
theorem v40 : e40.2.1.finish.Valid [e40.1] := by
  have hp : placed e40.2.1 e40.2.2.1 e40.2.2.2 = e40.1 := by decide
  rw [← hp]; exact Grid.one_sound e40.2.1 e40.2.2.1 e40.2.2.2 (by decide +kernel)
def e41 : Square × Grid.Record × Nat × Nat := ((-37, -17), ⟨59, 65, 81, ⟨35429, 56, 3⟩⟩, 22, 48)
theorem v41 : e41.2.1.finish.Valid [e41.1] := by
  have hp : placed e41.2.1 e41.2.2.1 e41.2.2.2 = e41.1 := by decide
  rw [← hp]; exact Grid.one_sound e41.2.1 e41.2.2.1 e41.2.2.2 (by decide +kernel)
def e42 : Square × Grid.Record × Nat × Nat := ((-41, -21), ⟨74, 52, 47, ⟨60727, 6, 1⟩⟩, 33, 31)
theorem v42 : e42.2.1.finish.Valid [e42.1] := by
  have hp : placed e42.2.1 e42.2.2.1 e42.2.2.2 = e42.1 := by decide
  rw [← hp]; exact Grid.one_sound e42.2.1 e42.2.2.1 e42.2.2.2 (by decide +kernel)
def e43 : Square × Grid.Record × Nat × Nat := ((-36, -15), ⟨54, 23, 58, ⟨29216, 46, 0⟩⟩, 18, 8)
theorem v43 : e43.2.1.finish.Valid [e43.1] := by
  have hp : placed e43.2.1 e43.2.2.1 e43.2.2.2 = e43.1 := by decide
  rw [← hp]; exact Grid.one_sound e43.2.1 e43.2.2.1 e43.2.2.2 (by decide +kernel)
def e44 : Square × Grid.Record × Nat × Nat := ((-26, -6), ⟨34, 51, 51, ⟨26991, 46, 3⟩⟩, 8, 45)
theorem v44 : e44.2.1.finish.Valid [e44.1] := by
  have hp : placed e44.2.1 e44.2.2.1 e44.2.2.2 = e44.1 := by decide
  rw [← hp]; exact Grid.one_sound e44.2.1 e44.2.2.1 e44.2.2.2 (by decide +kernel)
def e45 : Square × Grid.Record × Nat × Nat := ((-36, -16), ⟨60, 35, 79, ⟨14763, 6, 3⟩⟩, 24, 19)
theorem v45 : e45.2.1.finish.Valid [e45.1] := by
  have hp : placed e45.2.1 e45.2.2.1 e45.2.2.2 = e45.1 := by decide
  rw [← hp]; exact Grid.one_sound e45.2.1 e45.2.2.1 e45.2.2.2 (by decide +kernel)
def e46 : Square × Grid.Record × Nat × Nat := ((-29, -11), ⟨42, 23, 47, ⟨10951, 6, 3⟩⟩, 13, 12)
theorem v46 : e46.2.1.finish.Valid [e46.1] := by
  have hp : placed e46.2.1 e46.2.2.1 e46.2.2.2 = e46.1 := by decide
  rw [← hp]; exact Grid.one_sound e46.2.1 e46.2.2.1 e46.2.2.2 (by decide +kernel)
def e47 : Square × Grid.Record × Nat × Nat := ((-29, -3), ⟨40, 23, 39, ⟨10754, 29, 3⟩⟩, 11, 20)
theorem v47 : e47.2.1.finish.Valid [e47.1] := by
  have hp : placed e47.2.1 e47.2.2.1 e47.2.2.2 = e47.1 := by decide
  rw [← hp]; exact Grid.one_sound e47.2.1 e47.2.2.1 e47.2.2.2 (by decide +kernel)
def e48 : Square × Grid.Record × Nat × Nat := ((-40, -12), ⟨56, 62, 48, ⟨15778, 56, 2⟩⟩, 16, 50)
theorem v48 : e48.2.1.finish.Valid [e48.1] := by
  have hp : placed e48.2.1 e48.2.2.1 e48.2.2.2 = e48.1 := by decide
  rw [← hp]; exact Grid.one_sound e48.2.1 e48.2.2.1 e48.2.2.2 (by decide +kernel)
def e49 : Square × Grid.Record × Nat × Nat := ((-49, -21), ⟨65, 34, 52, ⟨19750, 6, 0⟩⟩, 16, 13)
theorem v49 : e49.2.1.finish.Valid [e49.1] := by
  have hp : placed e49.2.1 e49.2.2.1 e49.2.2.2 = e49.1 := by decide
  rw [← hp]; exact Grid.one_sound e49.2.1 e49.2.2.1 e49.2.2.2 (by decide +kernel)
def e50 : Square × Grid.Record × Nat × Nat := ((-29, -4), ⟨64, 23, 82, ⟨19006, 46, 0⟩⟩, 35, 19)
theorem v50 : e50.2.1.finish.Valid [e50.1] := by
  have hp : placed e50.2.1 e50.2.2.1 e50.2.2.2 = e50.1 := by decide
  rw [← hp]; exact Grid.one_sound e50.2.1 e50.2.2.1 e50.2.2.2 (by decide +kernel)
def e51 : Square × Grid.Record × Nat × Nat := ((-34, -11), ⟨38, 51, 48, ⟨12736, 56, 2⟩⟩, 4, 40)
theorem v51 : e51.2.1.finish.Valid [e51.1] := by
  have hp : placed e51.2.1 e51.2.2.1 e51.2.2.2 = e51.1 := by decide
  rw [← hp]; exact Grid.one_sound e51.2.1 e51.2.2.1 e51.2.2.2 (by decide +kernel)

def entries : List (Square × Grid.Record × Nat × Nat) := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51]

theorem all_valid : ∀ e ∈ entries, e.2.1.finish.Valid [e.1] := by
  intro e he
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v17
  · exact v18
  · exact v19
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v27
  · exact v28
  · exact v29
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v37
  · exact v38
  · exact v39
  · exact v40
  · exact v41
  · exact v42
  · exact v43
  · exact v44
  · exact v45
  · exact v46
  · exact v47
  · exact v48
  · exact v49
  · exact v50
  · exact v51

end Cert1.Walks15
