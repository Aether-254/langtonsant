import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Walks00
open AntSurgery AntSurgery.Grid Cert1

def e0 : Square × Grid.Record × Nat × Nat := ((-2, -3), ⟨24, 31, 33, ⟨12231, 6, 1⟩⟩, 22, 28)
theorem v0 : e0.2.1.finish.Valid [e0.1] := by
  have hp : placed e0.2.1 e0.2.2.1 e0.2.2.2 = e0.1 := by decide
  rw [← hp]; exact Grid.one_sound e0.2.1 e0.2.2.1 e0.2.2.2 (by decide +kernel)
def e1 : Square × Grid.Record × Nat × Nat := ((1, 1), ⟨24, 22, 32, ⟨9492, 6, 0⟩⟩, 25, 23)
theorem v1 : e1.2.1.finish.Valid [e1.1] := by
  have hp : placed e1.2.1 e1.2.2.1 e1.2.2.2 = e1.1 := by decide
  rw [← hp]; exact Grid.one_sound e1.2.1 e1.2.2.1 e1.2.2.2 (by decide +kernel)
def e2 : Square × Grid.Record × Nat × Nat := ((-3, 2), ⟨10, 17, 18, ⟨2134, 6, 2⟩⟩, 7, 19)
theorem v2 : e2.2.1.finish.Valid [e2.1] := by
  have hp : placed e2.2.1 e2.2.2.1 e2.2.2.2 = e2.1 := by decide
  rw [← hp]; exact Grid.one_sound e2.2.1 e2.2.2.1 e2.2.2.2 (by decide +kernel)
def e3 : Square × Grid.Record × Nat × Nat := ((-4, -3), ⟨17, 12, 18, ⟨4418, 6, 0⟩⟩, 13, 9)
theorem v3 : e3.2.1.finish.Valid [e3.1] := by
  have hp : placed e3.2.1 e3.2.2.1 e3.2.2.2 = e3.1 := by decide
  rw [← hp]; exact Grid.one_sound e3.2.1 e3.2.2.1 e3.2.2.2 (by decide +kernel)
def e4 : Square × Grid.Record × Nat × Nat := ((5, 4), ⟨16, 29, 21, ⟨5827, 56, 1⟩⟩, 21, 33)
theorem v4 : e4.2.1.finish.Valid [e4.1] := by
  have hp : placed e4.2.1 e4.2.2.1 e4.2.2.2 = e4.1 := by decide
  rw [← hp]; exact Grid.one_sound e4.2.1 e4.2.2.1 e4.2.2.2 (by decide +kernel)
def e5 : Square × Grid.Record × Nat × Nat := ((-6, 4), ⟨22, 7, 24, ⟨1236, 6, 0⟩⟩, 16, 11)
theorem v5 : e5.2.1.finish.Valid [e5.1] := by
  have hp : placed e5.2.1 e5.2.2.1 e5.2.2.2 = e5.1 := by decide
  rw [← hp]; exact Grid.one_sound e5.2.1 e5.2.2.1 e5.2.2.2 (by decide +kernel)
def e6 : Square × Grid.Record × Nat × Nat := ((7, 3), ⟨18, 19, 21, ⟨1903, 6, 3⟩⟩, 25, 22)
theorem v6 : e6.2.1.finish.Valid [e6.1] := by
  have hp : placed e6.2.1 e6.2.2.1 e6.2.2.2 = e6.1 := by decide
  rw [← hp]; exact Grid.one_sound e6.2.1 e6.2.2.1 e6.2.2.2 (by decide +kernel)
def e7 : Square × Grid.Record × Nat × Nat := ((7, 7), ⟨64, 63, 60, ⟨106368, 6, 2⟩⟩, 71, 70)
def gmid7 : Nat := 0xc00000000000000000000000000000000000000000000001800018066600000000000000000000000000000000000002c007240cc9000000000000000000000000000000000000023f208f06638000000000000000000000000000000000003d004b27f1328000000000000000000000000000000000004e4153d350040000000000000000000000000000000000008cc2c076bd040000000000000000000000000000000000008b50db555a960000000000000000000000000000000000005b10a224481f0000000000000000000000000000000000004f0ba79f6c07000000000000000000000000000000000000505fb1728ed7000000000000000000000000000000000000248d96aa9081000000000000000000000000000000000000245d1006ba450000000000000000000000000000000000003ee4d873dc00800000000000000000000000000000000000286241e20fd880000000000000000000000000000000000037921667de8c80000000000000000000000000000000000033db4165de5880000000000000000000000000000000000020e2ddc0d3dc80000000000000000000000000000000000024607717be9280000000000000000000000000000000001fa53f44bffc1d00000000000000000000000000000000002060bb15448bd8000000000000000000000000000000000041d878afebcc0a00000000000000000000000000000000004150a7f751cea90000000000000000000000000000000000415f484131dbcd0000000000000000000000000000000000b61d621e3216e400000000000000000000000000000000008a8dd336ea05c2000000000000000000000000000000000064e369f4e5e34a000000000000000000000000000000000056a0a19be0ce000000000000000000000000000000000000d8a5ecda7a931500000000000000000000000000000000046f58f9c1e554e8800000000000000000000000000000000d27fe30c344cc54800000000000000000000000000000001616a03029ce8de38000000000000000000000000000000010fc3680bf203f9b8000000000000000000000000000000008ad98f89bf30de7000000000000000000000000000000000b90ae5d95a0681d0000000000000000000000000000000016045e2203c4cff8800000000000000000000000000000001231c6f1468155ff40000000000000000000000000000000163b44244ef37eafc000000000000000000000000000000001a6656086ec4387c000000000000000000000000000000015016285cd2e0e35df80000000000000000000000000000012c942cdc69ed9928f4000000000000000000000000000000648f458d91781946ee00000000000000000000000000000109f376412fb48bc63e0000000000000000000000000000008dcf8a2bc8e0378fda18000000000000000000000000000025948ab804f1dbcba3e400000000000000000000000000001b03a1857554625b320200000000000000000000000000006358fa71950aa13efe2200000000000000000000000000003bac1c60e5077c87667a0000000000000000000000000000341209e8a53f0c21e60a000000000000000000000000000036d08dcb2e9835d13a340000000000000000000000000000dcc250617ae0d3392c68000000000000000000000000000110f2b7e1b84438f60f618000000000000000000000000c02733b74f14322a43c71a2400000000000000000000000181a757f25ae75622f5b9280e000000000000000000000002cc651bcc87f0f582ce41c0fa000000000000000000000003a8eaaae71e0095d50c34f9e0000000000000000000000001210d16b0555561ae000d3818000000000000000000000005a65ec039c7eff428000ed6900000000000000000000000074ac3a9084a3a38bc000403b00000000000000000000000022aa654da554372540003eb28000000000000000000000001b2496633b27305f8000007a40000000000000000000000003cb5c374288a8890000003b40000000000000000000000006daa11478ea1af90000000180000000000000000000000066cf45a7081973c080000003000000000000000000000000901301ef3a470bc8800000000000000000000000000000013d204e8d49222f0f8000000000000000000000000000000129cc651e6411f74680000000000000000000000000000000a015134f93a76294000000000000000000000000000000002e248f2188b4fa9400000000000000000000000000000001489ffe165f14279400000000000000000000000000000001dfae2b442806fdb1000000000000000000000000000000009f394ea771affd088000000000000000000000000000000066215a66e6908046800000000000000000000000000000000020cea41bb22e1300000000000000000000000000000000002026ac5795f106000000000000000000000000000000000020555f177ef0700000000000000000000000000000000000134b855f3ff84000000000000000000000000000000000000cf93855ce76460000000000000000000000000000000000000e8d39ad4c79000000000000000000000000000000000000027099d388a08000000000000000000000000000000000002ae4daaeb5988000000000000000000000000000000000003a27799d2548800000000000000000000000000000000000140fea0a54048000000000000000000000000000000000000d4842603e9480000000000000000000000000000000000001252dd0d85080000000000000000000000000000000000001e962c4f8190000000000000000000000000000000000000115fd62ec160000000000000000000000000000000000000112fb727a10000000000000000000000000000000000000011ef2af0110000000000000000000000000000000000000008e2f56211600000000000000000000000000000000000000c9156e2d5900000000000000000000000000000000000001f9bdd6ca1080000000000000000000000000000000000001f58f632438800000000000000000000000000000000000009ddb8047cb800000000000000000000000000000000000000fc0ef6f82800000000000000000000000000000000000017c409197ec00000000000000000000000000000000000001c29b214429000000000000000000000000000000000000009712e4b1d88000000000000000000000000000000000000067148e3d2680000000000000000000000000000000000000021ed33a2b0000000000000000000000000000000000000001e06613a7000000000000000000000000000000000000000000c00c21000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem v7_half1 : far (low 2 64 63 60) 53184
    (fun x y d g => Nat.beq x 40 && Nat.beq y 51 && Nat.beq d 0 && Nat.beq g gmid7)
    64 63 0 (flipped 0 (digit 71 70)) = true := by decide +kernel
theorem v7_half2 : far (low 2 64 63 60) 53184
    (fun x y d g => cond (Nat.beq d (Trail.trail 2 6).2.val)
      (near 312 (fun x' y' _ _ => !(low 2 64 63 69 x' y')) 6 x y d g) false)
    40 51 0 gmid7 = true := by decide +kernel
theorem v7 : e7.2.1.finish.Valid [e7.1] := by
  have hp : placed e7.2.1 71 70 = e7.1 := by decide
  rw [← hp]
  have hinit : Shows 64 63 64 63 0 (flipped 0 (digit 71 70)) (start [placed e7.2.1 71 70]) :=
    one_mark e7.2.1 71 70 (by decide)
  obtain ⟨hseen1, xm, ym, dm, gm, hsm, hmid⟩ :=
    far_walk (low 2 64 63 60) (fun z => Trail.level 2 z ≤ 2 * (60 : Nat))
      (fun x y => (low_ok 2 64 63 60 x y).mp) _ 53184 64 63 0 (flipped 0 (digit 71 70)) _ hinit v7_half1
  simp only [Bool.and_eq_true, Nat.beq_eq] at hmid
  obtain ⟨⟨⟨hxm, hym⟩, hdm⟩, hgm⟩ := hmid
  rw [hxm, hym, hdm, hgm] at hsm
  obtain ⟨hseen2, xf, yf, df, gf, hsf, hpass⟩ :=
    far_walk (low 2 64 63 60) (fun z => Trail.level 2 z ≤ 2 * (60 : Nat))
      (fun x y => (low_ok 2 64 63 60 x y).mp) _ 53184 40 51 0 gmid7 _ hsm v7_half2
  rw [← Walk.run_add, show (53184 : Nat) + 53184 = 106368 by omega] at hsf
  cases hdir : Nat.beq df (Trail.trail 2 6).2.val with
  | false => rw [hdir] at hpass; exact absurd hpass Bool.false_ne_true
  | true =>
    rw [hdir] at hpass
    simp only [Bool.cond_true] at hpass
    obtain ⟨hturns, x', y', d', g', htail, haway⟩ :=
      near_walk (fun x' y' _ _ => !(low 2 64 63 69 x' y')) 312 6 xf yf df gf _ hsf hpass
    have hhd : e7.2.1.finish.heading = 2 := rfl
    have htm : e7.2.1.finish.time = 106368 := rfl
    have hright : (Trail.trail 2 6).2 = (run 106368 (start [placed e7.2.1 71 70])).dir :=
      Fin.ext (hsf.dir.trans (Nat.eq_of_beq_eq_true hdir)).symm
    have hend : e7.2.1.finish.atStep [placed e7.2.1 71 70] 312 = ((x' : Int) - (64 : Nat), (y' : Int) - (63 : Nat)) := by
      unfold Finish.atStep; rw [htm, Walk.run_add]
      exact Prod.ext htail.posx htail.posy
    have hesc : 2 * (60 : Int) + 18 < Trail.level 2 (e7.2.1.finish.atStep [placed e7.2.1 71 70] 312) := by
      rw [hend]
      have hlow := low_ok 2 64 63 69 x' y'
      have hstop : ¬ low 2 64 63 69 x' y' = true := fun h => by rw [h] at haway; cases haway
      have hout := mt hlow.mpr hstop
      omega
    refine ⟨hright, ?_, ?_, ?_⟩
    · intro i hi; rw [htm, Walk.reads_add]; exact hturns i hi
    · intro z hz
      have hze : z = placed e7.2.1 71 70 := List.mem_singleton.mp hz
      subst hze
      rw [hhd]
      have hold : Trail.level 2 (placed e7.2.1 71 70) ≤ 2 * (60 : Int) := by decide
      omega
    · intro n hn
      rw [htm] at hn
      rw [hhd]
      by_cases h1 : n < 53184
      · have := hseen1 n h1; omega
      · have h2 : n - 53184 < 53184 := by omega
        have := hseen2 (n - 53184) h2
        rw [← Walk.run_add, show 53184 + (n - 53184) = n by omega] at this
        omega
def e8 : Square × Grid.Record × Nat × Nat := ((11, 6), ⟨18, 26, 45, ⟨14479, 6, 1⟩⟩, 29, 32)
theorem v8 : e8.2.1.finish.Valid [e8.1] := by
  have hp : placed e8.2.1 e8.2.2.1 e8.2.2.2 = e8.1 := by decide
  rw [← hp]; exact Grid.one_sound e8.2.1 e8.2.2.1 e8.2.2.2 (by decide +kernel)
def e9 : Square × Grid.Record × Nat × Nat := ((5, 11), ⟨11, 22, 22, ⟨2926, 26, 2⟩⟩, 16, 33)
theorem v9 : e9.2.1.finish.Valid [e9.1] := by
  have hp : placed e9.2.1 e9.2.2.1 e9.2.2.2 = e9.1 := by decide
  rw [← hp]; exact Grid.one_sound e9.2.1 e9.2.2.1 e9.2.2.2 (by decide +kernel)
def e10 : Square × Grid.Record × Nat × Nat := ((0, 10), ⟨19, 17, 22, ⟨6858, 6, 0⟩⟩, 19, 27)
theorem v10 : e10.2.1.finish.Valid [e10.1] := by
  have hp : placed e10.2.1 e10.2.2.1 e10.2.2.2 = e10.1 := by decide
  rw [← hp]; exact Grid.one_sound e10.2.1 e10.2.2.1 e10.2.2.2 (by decide +kernel)
def e11 : Square × Grid.Record × Nat × Nat := ((-3, 10), ⟨9, 22, 22, ⟨2782, 26, 2⟩⟩, 6, 32)
theorem v11 : e11.2.1.finish.Valid [e11.1] := by
  have hp : placed e11.2.1 e11.2.2.1 e11.2.2.2 = e11.1 := by decide
  rw [← hp]; exact Grid.one_sound e11.2.1 e11.2.2.1 e11.2.2.2 (by decide +kernel)
def e12 : Square × Grid.Record × Nat × Nat := ((14, 1), ⟨12, 14, 43, ⟨4871, 6, 1⟩⟩, 26, 15)
theorem v12 : e12.2.1.finish.Valid [e12.1] := by
  have hp : placed e12.2.1 e12.2.2.1 e12.2.2.2 = e12.1 := by decide
  rw [← hp]; exact Grid.one_sound e12.2.1 e12.2.2.1 e12.2.2.2 (by decide +kernel)
def e13 : Square × Grid.Record × Nat × Nat := ((14, -4), ⟨9, 9, 35, ⟨3889, 6, 1⟩⟩, 23, 5)
theorem v13 : e13.2.1.finish.Valid [e13.1] := by
  have hp : placed e13.2.1 e13.2.2.1 e13.2.2.2 = e13.1 := by decide
  rw [← hp]; exact Grid.one_sound e13.2.1 e13.2.2.1 e13.2.2.2 (by decide +kernel)
def e14 : Square × Grid.Record × Nat × Nat := ((15, 1), ⟨26, 19, 29, ⟨7931, 6, 3⟩⟩, 41, 20)
theorem v14 : e14.2.1.finish.Valid [e14.1] := by
  have hp : placed e14.2.1 e14.2.2.1 e14.2.2.2 = e14.1 := by decide
  rw [← hp]; exact Grid.one_sound e14.2.1 e14.2.2.1 e14.2.2.2 (by decide +kernel)
def e15 : Square × Grid.Record × Nat × Nat := ((16, 0), ⟨13, 18, 35, ⟨6443, 6, 1⟩⟩, 29, 18)
theorem v15 : e15.2.1.finish.Valid [e15.1] := by
  have hp : placed e15.2.1 e15.2.2.1 e15.2.2.2 = e15.1 := by decide
  rw [← hp]; exact Grid.one_sound e15.2.1 e15.2.2.1 e15.2.2.2 (by decide +kernel)
def e16 : Square × Grid.Record × Nat × Nat := ((19, 3), ⟨24, 27, 35, ⟨9171, 6, 3⟩⟩, 43, 30)
theorem v16 : e16.2.1.finish.Valid [e16.1] := by
  have hp : placed e16.2.1 e16.2.2.1 e16.2.2.2 = e16.1 := by decide
  rw [← hp]; exact Grid.one_sound e16.2.1 e16.2.2.1 e16.2.2.2 (by decide +kernel)
def e17 : Square × Grid.Record × Nat × Nat := ((18, 13), ⟨27, 12, 49, ⟨13889, 6, 1⟩⟩, 45, 25)
theorem v17 : e17.2.1.finish.Valid [e17.1] := by
  have hp : placed e17.2.1 e17.2.2.1 e17.2.2.2 = e17.1 := by decide
  rw [← hp]; exact Grid.one_sound e17.2.1 e17.2.2.1 e17.2.2.2 (by decide +kernel)
def e18 : Square × Grid.Record × Nat × Nat := ((13, 14), ⟨18, 23, 63, ⟨19419, 56, 1⟩⟩, 31, 37)
theorem v18 : e18.2.1.finish.Valid [e18.1] := by
  have hp : placed e18.2.1 e18.2.2.1 e18.2.2.2 = e18.1 := by decide
  rw [← hp]; exact Grid.one_sound e18.2.1 e18.2.2.1 e18.2.2.2 (by decide +kernel)
def e19 : Square × Grid.Record × Nat × Nat := ((9, 15), ⟨28, 23, 35, ⟨22987, 6, 3⟩⟩, 37, 38)
theorem v19 : e19.2.1.finish.Valid [e19.1] := by
  have hp : placed e19.2.1 e19.2.2.1 e19.2.2.2 = e19.1 := by decide
  rw [← hp]; exact Grid.one_sound e19.2.1 e19.2.2.1 e19.2.2.2 (by decide +kernel)
def e20 : Square × Grid.Record × Nat × Nat := ((4, 15), ⟨11, 21, 22, ⟨5454, 6, 2⟩⟩, 15, 36)
theorem v20 : e20.2.1.finish.Valid [e20.1] := by
  have hp : placed e20.2.1 e20.2.2.1 e20.2.2.2 = e20.1 := by decide
  rw [← hp]; exact Grid.one_sound e20.2.1 e20.2.2.1 e20.2.2.2 (by decide +kernel)
def e21 : Square × Grid.Record × Nat × Nat := ((1, 14), ⟨19, 40, 58, ⟨16604, 6, 2⟩⟩, 20, 54)
theorem v21 : e21.2.1.finish.Valid [e21.1] := by
  have hp : placed e21.2.1 e21.2.2.1 e21.2.2.2 = e21.1 := by decide
  rw [← hp]; exact Grid.one_sound e21.2.1 e21.2.2.1 e21.2.2.2 (by decide +kernel)
def e22 : Square × Grid.Record × Nat × Nat := ((1, -6), ⟨19, 11, 43, ⟨11771, 6, 1⟩⟩, 20, 5)
theorem v22 : e22.2.1.finish.Valid [e22.1] := by
  have hp : placed e22.2.1 e22.2.2.1 e22.2.2.2 = e22.1 := by decide
  rw [← hp]; exact Grid.one_sound e22.2.1 e22.2.2.1 e22.2.2.2 (by decide +kernel)
def e23 : Square × Grid.Record × Nat × Nat := ((20, 14), ⟨12, 33, 17, ⟨8749, 56, 3⟩⟩, 32, 47)
theorem v23 : e23.2.1.finish.Valid [e23.1] := by
  have hp : placed e23.2.1 e23.2.2.1 e23.2.2.2 = e23.1 := by decide
  rw [← hp]; exact Grid.one_sound e23.2.1 e23.2.2.1 e23.2.2.2 (by decide +kernel)
def e24 : Square × Grid.Record × Nat × Nat := ((6, -11), ⟨28, 23, 21, ⟨9905, 56, 3⟩⟩, 34, 12)
theorem v24 : e24.2.1.finish.Valid [e24.1] := by
  have hp : placed e24.2.1 e24.2.2.1 e24.2.2.2 = e24.1 := by decide
  rw [← hp]; exact Grid.one_sound e24.2.1 e24.2.2.1 e24.2.2.2 (by decide +kernel)
def e25 : Square × Grid.Record × Nat × Nat := ((6, -13), ⟨28, 18, 21, ⟨10181, 56, 3⟩⟩, 34, 5)
theorem v25 : e25.2.1.finish.Valid [e25.1] := by
  have hp : placed e25.2.1 e25.2.2.1 e25.2.2.2 = e25.1 := by decide
  rw [← hp]; exact Grid.one_sound e25.2.1 e25.2.2.1 e25.2.2.2 (by decide +kernel)
def e26 : Square × Grid.Record × Nat × Nat := ((24, -11), ⟨28, 24, 21, ⟨15157, 56, 3⟩⟩, 52, 13)
theorem v26 : e26.2.1.finish.Valid [e26.1] := by
  have hp : placed e26.2.1 e26.2.2.1 e26.2.2.2 = e26.1 := by decide
  rw [← hp]; exact Grid.one_sound e26.2.1 e26.2.2.1 e26.2.2.2 (by decide +kernel)
def e27 : Square × Grid.Record × Nat × Nat := ((20, -17), ⟨28, 25, 21, ⟨10329, 56, 3⟩⟩, 48, 8)
theorem v27 : e27.2.1.finish.Valid [e27.1] := by
  have hp : placed e27.2.1 e27.2.2.1 e27.2.2.2 = e27.1 := by decide
  rw [← hp]; exact Grid.one_sound e27.2.1 e27.2.2.1 e27.2.2.2 (by decide +kernel)
def e28 : Square × Grid.Record × Nat × Nat := ((23, -9), ⟨28, 26, 21, ⟨11165, 56, 3⟩⟩, 51, 17)
theorem v28 : e28.2.1.finish.Valid [e28.1] := by
  have hp : placed e28.2.1 e28.2.2.1 e28.2.2.2 = e28.1 := by decide
  rw [← hp]; exact Grid.one_sound e28.2.1 e28.2.2.1 e28.2.2.2 (by decide +kernel)
def e29 : Square × Grid.Record × Nat × Nat := ((22, -5), ⟨28, 18, 21, ⟨9977, 56, 3⟩⟩, 50, 13)
theorem v29 : e29.2.1.finish.Valid [e29.1] := by
  have hp : placed e29.2.1 e29.2.2.1 e29.2.2.2 = e29.1 := by decide
  rw [← hp]; exact Grid.one_sound e29.2.1 e29.2.2.1 e29.2.2.2 (by decide +kernel)
def e30 : Square × Grid.Record × Nat × Nat := ((23, 2), ⟨23, 26, 30, ⟨15598, 26, 0⟩⟩, 46, 28)
theorem v30 : e30.2.1.finish.Valid [e30.1] := by
  have hp : placed e30.2.1 e30.2.2.1 e30.2.2.2 = e30.1 := by decide
  rw [← hp]; exact Grid.one_sound e30.2.1 e30.2.2.1 e30.2.2.2 (by decide +kernel)
def e31 : Square × Grid.Record × Nat × Nat := ((4, 16), ⟨29, 20, 33, ⟨8401, 6, 3⟩⟩, 33, 36)
theorem v31 : e31.2.1.finish.Valid [e31.1] := by
  have hp : placed e31.2.1 e31.2.2.1 e31.2.2.2 = e31.1 := by decide
  rw [← hp]; exact Grid.one_sound e31.2.1 e31.2.2.1 e31.2.2.2 (by decide +kernel)
def e32 : Square × Grid.Record × Nat × Nat := ((-10, 11), ⟨19, 35, 21, ⟨13165, 56, 3⟩⟩, 9, 46)
theorem v32 : e32.2.1.finish.Valid [e32.1] := by
  have hp : placed e32.2.1 e32.2.2.1 e32.2.2.2 = e32.1 := by decide
  rw [← hp]; exact Grid.one_sound e32.2.1 e32.2.2.1 e32.2.2.2 (by decide +kernel)
def e33 : Square × Grid.Record × Nat × Nat := ((20, 8), ⟨28, 23, 21, ⟨10121, 56, 3⟩⟩, 48, 31)
theorem v33 : e33.2.1.finish.Valid [e33.1] := by
  have hp : placed e33.2.1 e33.2.2.1 e33.2.2.2 = e33.1 := by decide
  rw [← hp]; exact Grid.one_sound e33.2.1 e33.2.2.1 e33.2.2.2 (by decide +kernel)
def e34 : Square × Grid.Record × Nat × Nat := ((5, 18), ⟨15, 18, 30, ⟨7650, 6, 0⟩⟩, 20, 36)
theorem v34 : e34.2.1.finish.Valid [e34.1] := by
  have hp : placed e34.2.1 e34.2.2.1 e34.2.2.2 = e34.1 := by decide
  rw [← hp]; exact Grid.one_sound e34.2.1 e34.2.2.1 e34.2.2.2 (by decide +kernel)
def e35 : Square × Grid.Record × Nat × Nat := ((4, 19), ⟨33, 43, 35, ⟨28187, 46, 3⟩⟩, 37, 62)
theorem v35 : e35.2.1.finish.Valid [e35.1] := by
  have hp : placed e35.2.1 e35.2.2.1 e35.2.2.2 = e35.1 := by decide
  rw [← hp]; exact Grid.one_sound e35.2.1 e35.2.2.1 e35.2.2.2 (by decide +kernel)
def e36 : Square × Grid.Record × Nat × Nat := ((-14, 10), ⟨36, 20, 29, ⟨17551, 6, 3⟩⟩, 22, 30)
theorem v36 : e36.2.1.finish.Valid [e36.1] := by
  have hp : placed e36.2.1 e36.2.2.1 e36.2.2.2 = e36.1 := by decide
  rw [← hp]; exact Grid.one_sound e36.2.1 e36.2.2.1 e36.2.2.2 (by decide +kernel)
def e37 : Square × Grid.Record × Nat × Nat := ((-6, -10), ⟨28, 23, 21, ⟨10129, 56, 3⟩⟩, 22, 13)
theorem v37 : e37.2.1.finish.Valid [e37.1] := by
  have hp : placed e37.2.1 e37.2.2.1 e37.2.2.2 = e37.1 := by decide
  rw [← hp]; exact Grid.one_sound e37.2.1 e37.2.2.1 e37.2.2.2 (by decide +kernel)
def e38 : Square × Grid.Record × Nat × Nat := ((23, -18), ⟨28, 25, 21, ⟨10077, 56, 3⟩⟩, 51, 7)
theorem v38 : e38.2.1.finish.Valid [e38.1] := by
  have hp : placed e38.2.1 e38.2.2.1 e38.2.2.2 = e38.1 := by decide
  rw [← hp]; exact Grid.one_sound e38.2.1 e38.2.2.1 e38.2.2.2 (by decide +kernel)
def e39 : Square × Grid.Record × Nat × Nat := ((9, 20), ⟨23, 23, 30, ⟨9686, 26, 0⟩⟩, 32, 43)
theorem v39 : e39.2.1.finish.Valid [e39.1] := by
  have hp : placed e39.2.1 e39.2.2.1 e39.2.2.2 = e39.1 := by decide
  rw [← hp]; exact Grid.one_sound e39.2.1 e39.2.2.1 e39.2.2.2 (by decide +kernel)
def e40 : Square × Grid.Record × Nat × Nat := ((11, 20), ⟨28, 23, 21, ⟨10157, 56, 3⟩⟩, 39, 43)
theorem v40 : e40.2.1.finish.Valid [e40.1] := by
  have hp : placed e40.2.1 e40.2.2.1 e40.2.2.2 = e40.1 := by decide
  rw [← hp]; exact Grid.one_sound e40.2.1 e40.2.2.1 e40.2.2.2 (by decide +kernel)
def e41 : Square × Grid.Record × Nat × Nat := ((-10, 20), ⟨26, 23, 44, ⟨10576, 6, 0⟩⟩, 16, 43)
theorem v41 : e41.2.1.finish.Valid [e41.1] := by
  have hp : placed e41.2.1 e41.2.2.1 e41.2.2.2 = e41.1 := by decide
  rw [← hp]; exact Grid.one_sound e41.2.1 e41.2.2.1 e41.2.2.2 (by decide +kernel)
def e42 : Square × Grid.Record × Nat × Nat := ((-14, 16), ⟨43, 23, 43, ⟨18785, 6, 3⟩⟩, 29, 39)
theorem v42 : e42.2.1.finish.Valid [e42.1] := by
  have hp : placed e42.2.1 e42.2.2.1 e42.2.2.2 = e42.1 := by decide
  rw [← hp]; exact Grid.one_sound e42.2.1 e42.2.2.1 e42.2.2.2 (by decide +kernel)
def e43 : Square × Grid.Record × Nat × Nat := ((-16, 8), ⟨25, 23, 46, ⟨10670, 6, 0⟩⟩, 9, 31)
theorem v43 : e43.2.1.finish.Valid [e43.1] := by
  have hp : placed e43.2.1 e43.2.2.1 e43.2.2.2 = e43.1 := by decide
  rw [← hp]; exact Grid.one_sound e43.2.1 e43.2.2.1 e43.2.2.2 (by decide +kernel)
def e44 : Square × Grid.Record × Nat × Nat := ((-17, 15), ⟨28, 23, 21, ⟨10141, 56, 3⟩⟩, 11, 38)
theorem v44 : e44.2.1.finish.Valid [e44.1] := by
  have hp : placed e44.2.1 e44.2.2.1 e44.2.2.2 = e44.1 := by decide
  rw [← hp]; exact Grid.one_sound e44.2.1 e44.2.2.1 e44.2.2.2 (by decide +kernel)
def e45 : Square × Grid.Record × Nat × Nat := ((-19, 7), ⟨30, 23, 21, ⟨10243, 38, 3⟩⟩, 11, 30)
theorem v45 : e45.2.1.finish.Valid [e45.1] := by
  have hp : placed e45.2.1 e45.2.2.1 e45.2.2.2 = e45.1 := by decide
  rw [← hp]; exact Grid.one_sound e45.2.1 e45.2.2.1 e45.2.2.2 (by decide +kernel)
def e46 : Square × Grid.Record × Nat × Nat := ((-27, -4), ⟨50, 55, 59, ⟨24611, 46, 3⟩⟩, 23, 51)
theorem v46 : e46.2.1.finish.Valid [e46.1] := by
  have hp : placed e46.2.1 e46.2.2.1 e46.2.2.2 = e46.1 := by decide
  rw [← hp]; exact Grid.one_sound e46.2.1 e46.2.2.1 e46.2.2.2 (by decide +kernel)
def e47 : Square × Grid.Record × Nat × Nat := ((-31, -7), ⟨35, 49, 48, ⟨12632, 56, 2⟩⟩, 4, 42)
theorem v47 : e47.2.1.finish.Valid [e47.1] := by
  have hp : placed e47.2.1 e47.2.2.1 e47.2.2.2 = e47.1 := by decide
  rw [← hp]; exact Grid.one_sound e47.2.1 e47.2.2.1 e47.2.2.2 (by decide +kernel)
def e48 : Square × Grid.Record × Nat × Nat := ((-34, -16), ⟨53, 29, 48, ⟨26190, 6, 0⟩⟩, 19, 13)
theorem v48 : e48.2.1.finish.Valid [e48.1] := by
  have hp : placed e48.2.1 e48.2.2.1 e48.2.2.2 = e48.1 := by decide
  rw [← hp]; exact Grid.one_sound e48.2.1 e48.2.2.1 e48.2.2.2 (by decide +kernel)
def e49 : Square × Grid.Record × Nat × Nat := ((-22, 4), ⟨34, 23, 31, ⟨21263, 6, 3⟩⟩, 12, 27)
theorem v49 : e49.2.1.finish.Valid [e49.1] := by
  have hp : placed e49.2.1 e49.2.2.1 e49.2.2.2 = e49.1 := by decide
  rw [← hp]; exact Grid.one_sound e49.2.1 e49.2.2.1 e49.2.2.2 (by decide +kernel)
def e50 : Square × Grid.Record × Nat × Nat := ((-28, -2), ⟨40, 23, 43, ⟨10947, 6, 3⟩⟩, 12, 21)
theorem v50 : e50.2.1.finish.Valid [e50.1] := by
  have hp : placed e50.2.1 e50.2.2.1 e50.2.2.2 = e50.1 := by decide
  rw [← hp]; exact Grid.one_sound e50.2.1 e50.2.2.1 e50.2.2.2 (by decide +kernel)

def entries : List (Square × Grid.Record × Nat × Nat) := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50]

theorem all_valid : ∀ e ∈ entries, e.2.1.finish.Valid [e.1] := by
  intro e he
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Cert1.Walks00
