import BasinChunks

/-! A proposed table; the closed computation checks every transition. -/
namespace LangtonsAnt.Basin.Ribbon

def book1 : Bank := [
  (0x0,0x0),
  (0x1008000000,0x0),
  (0x40200000000000,0x0),
  (0x1008000000000000000,0x0),
  (0x403008000000,0x6),
  (0x40201008000000,0x0),
  (0x1008000001008000000,0x0),
  (0x100c0200000000000,0x18),
  (0x1008040200000000000,0x0),
  (0x10140802008000000,0x1e),
  (0x40603008000000,0x6),
  (0x1008000403008000000,0x6),
  (0x40000008000000,0x0),
  (0x100c0201008000000,0x18),
  (0x1008040201008000000,0x0),
  (0x10180c0200000000000,0x18),
  (0x1000000200000000000,0x0),
  (0x1018140802008000000,0x1e),
  (0x40402008000000,0x6),
  (0x100c0603008000000,0x1e),
  (0x1008040603008000000,0x6),
  (0x1000140e02008000000,0xe),
  (0x100c0000008000000,0x18),
  (0x1008040000008000000,0x0),
  (0x10180c0201008000000,0x18),
  (0x1000000201008000000,0x0),
  (0x1010080200000000000,0x18),
  (0x4058200803000000000,0x3e),
  (0x1010100802008000000,0x1e),
  (0x100c0402008000000,0x1e),
  (0x1008040402008000000,0x6),
  (0x10180c0603008000000,0x1e),
  (0x1000000603008000000,0x6),
  (0x10101c0e02008000000,0x1e),
  (0x10180c0000008000000,0x18),
  (0x1000000000008000000,0x0),
  (0x1010080201008000000,0x18),
  (0x4058240a03000000000,0x3e),
  (0x1010140a02008000000,0x1e),
  (0x10180c0402008000000,0x1e),
  (0x1000000402008000000,0x6),
  (0x1010080603008000000,0x1e),
  (0x1000100e03008000000,0xe),
  (0x1010080000008000000,0x18),
  (0x1000040200008000000,0x0),
  (0x4058240802000000000,0x3e),
  (0x4050200a03000000000,0x3e),
  (0x1010080402008000000,0x1e),
  (0x1000040602008000000,0x6),
  (0x1010000203008000000,0x1e),
  (0x1000100c02008000000,0xe),
  (0x4058240803008000000,0x3e),
  (0x10100c0200008000000,0x18),
  (0x4050200802000000000,0x3e),
  (0x5058200a03000000000,0x3e),
  (0x10100c0602008000000,0x1e),
  (0x1010000002008000000,0x1e),
  (0x1040582209038000000,0x1f),
  (0x4050200803008000000,0x3e),
  (0x4050240a02000000000,0x3e),
  (0x5058200802000000000,0x3e),
  (0x1010040202008000000,0x1e),
  (0x1040582008038000000,0x1f),
  (0x104050240a028000000,0x1f),
  (0x4050240a03008000000,0x3e),
  (0x5058200803008000000,0x3e),
  (0x5058240a02000000000,0x3e),
  (0x60484c250a81e53380903000,0x3f),
  (0x10405c2208038000000,0x1f),
  (0x104054260a028000000,0x1f),
  (0x4050240802008000000,0x3e),
  (0x5058240a03008000000,0x3e),
  (0x5050200a02000000000,0x3e),
  (0x60484c250a81c52380903000,0x3f),
  (0x60484c250a01a53380903000,0x3f),
  (0x60484d258a81e53380903000,0x3f),
  (0x60484c250880e53380903000,0x3f),
  (0x10505c260a028000000,0x1f),
  (0x5058240802008000000,0x3e),
  (0x5050200a03008000000,0x3e),
  (0x60484c250a81c53388903000,0x3f),
  (0x60484c250ac1e52380903000,0x3f),
  (0x60484d258a81c52380903000,0x3f),
  (0x60484c250a01852380903000,0x3f),
  (0x60484d258a01a53380903000,0x3f),
  (0x60484c250880c52380903000,0x3f),
  (0x60484c250800a53380903000,0x3f),
  (0x60484d258880e53380903000,0x3f),
  (0x5050200802008000000,0x3e),
  (0x60484c250ac1e53388903000,0x3f),
  (0x60484d258a81c53388903000,0x3f),
  (0x60484d258ac1e52380903000,0x3f),
  (0x60484c250a01853388903000,0x3f),
  (0x60484c250a41a52380903000,0x3f),
  (0x60484d258a01852380903000,0x3f),
  (0x60484c250880c53388903000,0x3f),
  (0x60484c2508c0e52380903000,0x3f),
  (0x60484d258880c52380903000,0x3f),
  (0x60484c250800852380903000,0x3f),
  (0x60484d258800a53380903000,0x3f),
  (0x5050240a02008000000,0x3e),
  (0x60484c250ac1c52388903000,0x3f),
  (0x60484d258ac1e53388903000,0x3f),
  (0x60484d250a41a52388903000,0x3f),
  (0x60484d250a81e52380903000,0x3f),
  (0x60484c250a41a53388903000,0x3f),
  (0x60484d258a01853388903000,0x3f),
  (0x60484d258a41a52380903000,0x3f),
  (0x60484c2508c0e53388903000,0x3f),
  (0x60484d258880c53388903000,0x3f),
  (0x60484d2588c0e52380903000,0x3f),
  (0x60484c250800853388903000,0x3f),
  (0x60484c250840a52380903000,0x3f),
  (0x60484d258800852380903000,0x3f),
  (0x60484d258ac1c52388903000,0x3f),
  (0x60484d250a81e53388903000,0x3f),
  (0x60484d250a01a52380903000,0x3f),
  (0x60484c250a41852388903000,0x3f),
  (0x60484d258a41a53388903000,0x3f),
  (0x60484c2508c0c52388903000,0x3f),
  (0x60484d2588c0e53388903000,0x3f),
  (0x60484d250840a52388903000,0x3f),
  (0x60484d250880e52380903000,0x3f),
  (0x60484c250840a53388903000,0x3f),
  (0x60484d258800853388903000,0x3f),
  (0x60484d258840a52380903000,0x3f),
  (0x60484d250a81c52388903000,0x3f),
  (0x60484d250a01a53388903000,0x3f),
  (0x60484d258a41852388903000,0x3f),
  (0x60484d2588c0c52388903000,0x3f),
  (0x60484d250880e53388903000,0x3f),
  (0x60484d250800a52380903000,0x3f),
  (0x60484c250840852388903000,0x3f),
  (0x60484d258840a53388903000,0x3f),
  (0x60484d250ac1e52388903000,0x3f),
  (0x60484d250a01852388903000,0x3f),
  (0x60484d250880c52388903000,0x3f),
  (0x60484d250800a53388903000,0x3f),
  (0x60484d258840852388903000,0x3f),
  (0x60484d2508c0e52388903000,0x3f),
  (0x60484d250800852388903000,0x3f)]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem tested1_000 : covers book1 1 0 8=true := by decide +kernel
theorem tested1_008 : covers book1 1 8 8=true := by decide +kernel
theorem tested1_016 : covers book1 1 16 8=true := by decide +kernel
theorem tested1_024 : covers book1 1 24 3=true := by decide +kernel
theorem tested1_027 : covers book1 1 27 5=true := by decide +kernel
theorem tested1_032 : covers book1 1 32 7=true := by decide +kernel
theorem tested1_039 : covers book1 1 39 7=true := by decide +kernel
theorem tested1_046 : covers book1 1 46 3=true := by decide +kernel
theorem tested1_049 : covers book1 1 49 2=true := by decide +kernel
theorem tested1_051 : covers book1 1 51 2=true := by decide +kernel
theorem tested1_053 : covers book1 1 53 4=true := by decide +kernel
theorem tested1_057 : covers book1 1 57 4=true := by decide +kernel
theorem tested1_061 : covers book1 1 61 1=true := by decide +kernel
theorem tested1_062 : covers book1 1 62 2=true := by decide +kernel
theorem tested1_064 : covers book1 1 64 4=true := by decide +kernel
theorem tested1_068 : covers book1 1 68 1=true := by decide +kernel
theorem tested1_069 : covers book1 1 69 5=true := by decide +kernel
theorem tested1_074 : covers book1 1 74 5=true := by decide +kernel
theorem tested1_079 : covers book1 1 79 5=true := by decide +kernel
theorem tested1_084 : covers book1 1 84 8=true := by decide +kernel
theorem tested1_092 : covers book1 1 92 8=true := by decide +kernel
theorem tested1_100 : covers book1 1 100 8=true := by decide +kernel
theorem tested1_108 : covers book1 1 108 8=true := by decide +kernel
theorem tested1_116 : covers book1 1 116 8=true := by decide +kernel
theorem tested1_124 : covers book1 1 124 8=true := by decide +kernel
theorem tested1_132 : covers book1 1 132 8=true := by decide +kernel
theorem tested1_140 : covers book1 1 140 1=true := by decide +kernel

theorem approved1 : Valid book1 1=true :=
  complete (k:=141) (by decide) (by decide)
    (join (j:=62) (k:=79)
      (join (j:=39) (k:=23)
        (join (j:=24) (k:=15)
          (join (j:=8) (k:=16)
            tested1_000
            (join (j:=8) (k:=8)
              tested1_008
              tested1_016))
          (join (j:=3) (k:=12)
            tested1_024
            (join (j:=5) (k:=7)
              tested1_027
              tested1_032)))
        (join (j:=12) (k:=11)
          (join (j:=7) (k:=5)
            tested1_039
            (join (j:=3) (k:=2)
              tested1_046
              tested1_049))
          (join (j:=6) (k:=5)
            (join (j:=2) (k:=4)
              tested1_051
              tested1_053)
            (join (j:=4) (k:=1)
              tested1_057
              tested1_061))))
      (join (j:=30) (k:=49)
        (join (j:=7) (k:=23)
          (join (j:=2) (k:=5)
            tested1_062
            (join (j:=4) (k:=1)
              tested1_064
              tested1_068))
          (join (j:=10) (k:=13)
            (join (j:=5) (k:=5)
              tested1_069
              tested1_074)
            (join (j:=5) (k:=8)
              tested1_079
              tested1_084)))
        (join (j:=24) (k:=25)
          (join (j:=8) (k:=16)
            tested1_092
            (join (j:=8) (k:=8)
              tested1_100
              tested1_108))
          (join (j:=16) (k:=9)
            (join (j:=8) (k:=8)
              tested1_116
              tested1_124)
            (join (j:=8) (k:=1)
              tested1_132
              tested1_140)))))

end LangtonsAnt.Basin.Ribbon
