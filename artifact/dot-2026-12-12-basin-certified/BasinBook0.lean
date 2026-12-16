import BasinChunks

/-! A proposed table; the closed computation checks every transition. -/
namespace LangtonsAnt.Basin.Ribbon

def book0 : Bank := [
  (0x0,0x0),
  (0x201000000000,0x0),
  (0x8040000000000000,0x0),
  (0x80601000000000,0x18),
  (0x8040201000000000,0x0),
  (0x2018040000000000000,0x60),
  (0x2028100401000000000,0x78),
  (0x80c0601000000000,0x18),
  (0x8000001000000000,0x0),
  (0x2018040201000000000,0x60),
  (0x8080401000000000,0x18),
  (0x20180c0601000000000,0x78),
  (0x202c1004018000000,0x3e),
  (0x2018000001000000000,0x60),
  (0x2018080401000000000,0x78),
  (0x202c1205018000000,0x3e),
  (0x20002c1c04018000000,0x7e),
  (0x202c1204010000000,0x3e),
  (0x20281005018000000,0x3e),
  (0x200028022f1c0481800,0x7f),
  (0x20002c1e05018000000,0x7e),
  (0x20203c1c04018000000,0x7e),
  (0x20281004010000000,0x3e),
  (0x282c1005018000000,0x3e),
  (0x20082c022f1c0481800,0x7f),
  (0x20002c1e04010000000,0x7e),
  (0x2000281c05018000000,0x7e),
  (0x20203c1e05018000000,0x7e),
  (0x202038022f1c0481800,0x7f),
  (0x20281205010000000,0x3e),
  (0x282c1004010000000,0x3e),
  (0x20382c1005018000000,0x7e),
  (0x200828002f1c0481800,0x7f),
  (0x2000281c04010000000,0x7e),
  (0x20203c1e04010000000,0x7e),
  (0x200028002f1c8481800,0x7f),
  (0x20082c1c05018000000,0x7e),
  (0x2020381c05018000000,0x7e),
  (0x20283c022f1c0481800,0x7f),
  (0x282c1205010000000,0x3e),
  (0x20382c1004010000000,0x7e),
  (0x30302c128540c291c8481800,0x7f),
  (0x200828203f1c0481800,0x7f),
  (0x2000281e05010000000,0x7e),
  (0x20082c1c04010000000,0x7e),
  (0x2020381c04010000000,0x7e),
  (0x200028002e1c0481800,0x7f),
  (0x200028203f1c8481800,0x7f),
  (0x20082c002f1c8481800,0x7f),
  (0x202038002f1c8481800,0x7f),
  (0x20283c1c05018000000,0x7e),
  (0x202838002f1c0481800,0x7f),
  (0x28281005010000000,0x3e),
  (0x20382c1205010000000,0x7e),
  (0x30302c128540c281c0481800,0x7f),
  (0x30302e138540c291c8481800,0x7f),
  (0x30262791044311c0481800,0x7f),
  (0x20082c1e05010000000,0x7e),
  (0x2020381e05010000000,0x7e),
  (0x20283c1c04010000000,0x7e),
  (0x20082c002e1c0481800,0x7f),
  (0x200028203e1c0481800,0x7f),
  (0x30262711044311c8481800,0x7f),
  (0x20082c203f1c8481800,0x7f),
  (0x202038002e1c0481800,0x7f),
  (0x202038203f1c8481800,0x7f),
  (0x20283c002f1c8481800,0x7f),
  (0x202838203f1c0481800,0x7f),
  (0x2038281005010000000,0x7e),
  (0x30302c128540e291c0481800,0x7f),
  (0x30302e138540c281c0481800,0x7f),
  (0x2008281c05010000000,0x7e),
  (0x20283c1e05010000000,0x7e),
  (0x200028223f1c0481800,0x7f),
  (0x20082c203e1c0481800,0x7f),
  (0x30262711044301c0481800,0x7f),
  (0x30262791444311c8481800,0x7f),
  (0x20283c002e1c0481800,0x7f),
  (0x202038203e1c0481800,0x7f),
  (0x30322c12850371c8481800,0x7f),
  (0x20283c203f1c8481800,0x7f),
  (0x30322c92850371c0481800,0x7f),
  (0x30302c128500c291c0481800,0x7f),
  (0x30302e138540e291c0481800,0x7f),
  (0x2028381c05010000000,0x7e),
  (0x20082c223f1c0481800,0x7f),
  (0x30262711046311c0481800,0x7f),
  (0x30262791444301c0481800,0x7f),
  (0x202038223f1c0481800,0x7f),
  (0x20283c203e1c0481800,0x7f),
  (0x30322c12850361c0481800,0x7f),
  (0x30322c92c50371c8481800,0x7f),
  (0x30302e138500c291c0481800,0x7f),
  (0x30262791446311c0481800,0x7f),
  (0x20283c223f1c0481800,0x7f),
  (0x30322c12852371c0481800,0x7f),
  (0x30322c92c50361c0481800,0x7f),
  (0x30322c92c52371c0481800,0x7f)]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem tested0_000 : covers book0 0 0 6=true := by decide +kernel
theorem tested0_006 : covers book0 0 6 3=true := by decide +kernel
theorem tested0_009 : covers book0 0 9 3=true := by decide +kernel
theorem tested0_012 : covers book0 0 12 2=true := by decide +kernel
theorem tested0_014 : covers book0 0 14 2=true := by decide +kernel
theorem tested0_016 : covers book0 0 16 2=true := by decide +kernel
theorem tested0_018 : covers book0 0 18 3=true := by decide +kernel
theorem tested0_021 : covers book0 0 21 2=true := by decide +kernel
theorem tested0_023 : covers book0 0 23 3=true := by decide +kernel
theorem tested0_026 : covers book0 0 26 3=true := by decide +kernel
theorem tested0_029 : covers book0 0 29 3=true := by decide +kernel
theorem tested0_032 : covers book0 0 32 4=true := by decide +kernel
theorem tested0_036 : covers book0 0 36 5=true := by decide +kernel
theorem tested0_041 : covers book0 0 41 6=true := by decide +kernel
theorem tested0_047 : covers book0 0 47 3=true := by decide +kernel
theorem tested0_050 : covers book0 0 50 2=true := by decide +kernel
theorem tested0_052 : covers book0 0 52 5=true := by decide +kernel
theorem tested0_057 : covers book0 0 57 6=true := by decide +kernel
theorem tested0_063 : covers book0 0 63 3=true := by decide +kernel
theorem tested0_066 : covers book0 0 66 2=true := by decide +kernel
theorem tested0_068 : covers book0 0 68 3=true := by decide +kernel
theorem tested0_071 : covers book0 0 71 7=true := by decide +kernel
theorem tested0_078 : covers book0 0 78 2=true := by decide +kernel
theorem tested0_080 : covers book0 0 80 1=true := by decide +kernel
theorem tested0_081 : covers book0 0 81 1=true := by decide +kernel
theorem tested0_082 : covers book0 0 82 4=true := by decide +kernel
theorem tested0_086 : covers book0 0 86 1=true := by decide +kernel
theorem tested0_087 : covers book0 0 87 4=true := by decide +kernel
theorem tested0_091 : covers book0 0 91 1=true := by decide +kernel
theorem tested0_092 : covers book0 0 92 2=true := by decide +kernel
theorem tested0_094 : covers book0 0 94 4=true := by decide +kernel

theorem approved0 : Valid book0 0=true :=
  complete (k:=98) (by decide) (by decide)
    (join (j:=50) (k:=48)
      (join (j:=21) (k:=29)
        (join (j:=12) (k:=9)
          (join (j:=6) (k:=6)
            tested0_000
            (join (j:=3) (k:=3)
              tested0_006
              tested0_009))
          (join (j:=4) (k:=5)
            (join (j:=2) (k:=2)
              tested0_012
              tested0_014)
            (join (j:=2) (k:=3)
              tested0_016
              tested0_018)))
        (join (j:=11) (k:=18)
          (join (j:=5) (k:=6)
            (join (j:=2) (k:=3)
              tested0_021
              tested0_023)
            (join (j:=3) (k:=3)
              tested0_026
              tested0_029))
          (join (j:=9) (k:=9)
            (join (j:=4) (k:=5)
              tested0_032
              tested0_036)
            (join (j:=6) (k:=3)
              tested0_041
              tested0_047))))
      (join (j:=30) (k:=18)
        (join (j:=16) (k:=14)
          (join (j:=7) (k:=9)
            (join (j:=2) (k:=5)
              tested0_050
              tested0_052)
            (join (j:=6) (k:=3)
              tested0_057
              tested0_063))
          (join (j:=5) (k:=9)
            (join (j:=2) (k:=3)
              tested0_066
              tested0_068)
            (join (j:=7) (k:=2)
              tested0_071
              tested0_078)))
        (join (j:=7) (k:=11)
          (join (j:=2) (k:=5)
            (join (j:=1) (k:=1)
              tested0_080
              tested0_081)
            (join (j:=4) (k:=1)
              tested0_082
              tested0_086))
          (join (j:=5) (k:=6)
            (join (j:=4) (k:=1)
              tested0_087
              tested0_091)
            (join (j:=2) (k:=4)
              tested0_092
              tested0_094)))))

end LangtonsAnt.Basin.Ribbon
