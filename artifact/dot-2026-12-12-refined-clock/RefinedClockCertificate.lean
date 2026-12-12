import RefinedClockSearch

namespace LangtonsAnt.FrontClock.Refined

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem safe_blank : check 9 [] fresh 0 0 true = true :=
  by decide +kernel

theorem safe_p2 : check 11 [] (seed p2) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_000 : check 15 [false,false,false] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_00100 : check 15 [false,false,true,false,false] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_00101 : check 15 [false,false,true,false,true] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_0010 : check 15 [false,false,true,false] (seed p6) 0 0 true = true :=
  split_check safe_p6_00100 safe_p6_00101

private theorem safe_p6_0011 : check 15 [false,false,true,true] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_001 : check 15 [false,false,true] (seed p6) 0 0 true = true :=
  split_check safe_p6_0010 safe_p6_0011

private theorem safe_p6_00 : check 15 [false,false] (seed p6) 0 0 true = true :=
  split_check safe_p6_000 safe_p6_001

private theorem safe_p6_0100 : check 15 [false,true,false,false] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_01010 : check 15 [false,true,false,true,false] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_01011 : check 15 [false,true,false,true,true] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_0101 : check 15 [false,true,false,true] (seed p6) 0 0 true = true :=
  split_check safe_p6_01010 safe_p6_01011

private theorem safe_p6_010 : check 15 [false,true,false] (seed p6) 0 0 true = true :=
  split_check safe_p6_0100 safe_p6_0101

private theorem safe_p6_01100 : check 15 [false,true,true,false,false] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_01101 : check 15 [false,true,true,false,true] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_0110 : check 15 [false,true,true,false] (seed p6) 0 0 true = true :=
  split_check safe_p6_01100 safe_p6_01101

private theorem safe_p6_0111 : check 15 [false,true,true,true] (seed p6) 0 0 true = true :=
  by decide +kernel

private theorem safe_p6_011 : check 15 [false,true,true] (seed p6) 0 0 true = true :=
  split_check safe_p6_0110 safe_p6_0111

private theorem safe_p6_01 : check 15 [false,true] (seed p6) 0 0 true = true :=
  split_check safe_p6_010 safe_p6_011

private theorem safe_p6_0 : check 15 [false] (seed p6) 0 0 true = true :=
  split_check safe_p6_00 safe_p6_01

private theorem safe_p6_1 : check 15 [true] (seed p6) 0 0 true = true :=
  by decide +kernel

theorem safe_p6 : check 15 [] (seed p6) 0 0 true = true :=
  split_check safe_p6_0 safe_p6_1

private theorem safe_q6_0000 : check 15 [false,false,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_0001 : check 15 [false,false,false,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_000 : check 15 [false,false,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_0000 safe_q6_0001

private theorem safe_q6_001 : check 15 [false,false,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_00 : check 15 [false,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_000 safe_q6_001

private theorem safe_q6_01000 : check 15 [false,true,false,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_010010 : check 15 [false,true,false,false,true,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_010011 : check 15 [false,true,false,false,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_01001 : check 15 [false,true,false,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_010010 safe_q6_010011

private theorem safe_q6_0100 : check 15 [false,true,false,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_01000 safe_q6_01001

private theorem safe_q6_010100 : check 15 [false,true,false,true,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_010101 : check 15 [false,true,false,true,false,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_01010 : check 15 [false,true,false,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_010100 safe_q6_010101

private theorem safe_q6_01011 : check 15 [false,true,false,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_0101 : check 15 [false,true,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_01010 safe_q6_01011

private theorem safe_q6_010 : check 15 [false,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_0100 safe_q6_0101

private theorem safe_q6_01100 : check 15 [false,true,true,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_011010 : check 15 [false,true,true,false,true,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_011011 : check 15 [false,true,true,false,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_01101 : check 15 [false,true,true,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_011010 safe_q6_011011

private theorem safe_q6_0110 : check 15 [false,true,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_01100 safe_q6_01101

private theorem safe_q6_0111 : check 15 [false,true,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_011 : check 15 [false,true,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_0110 safe_q6_0111

private theorem safe_q6_01 : check 15 [false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_010 safe_q6_011

private theorem safe_q6_0 : check 15 [false] (seed q6) 0 0 true = true :=
  split_check safe_q6_00 safe_q6_01

private theorem safe_q6_1000 : check 15 [true,false,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_100100 : check 15 [true,false,false,true,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_100101 : check 15 [true,false,false,true,false,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_10010 : check 15 [true,false,false,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_100100 safe_q6_100101

private theorem safe_q6_10011 : check 15 [true,false,false,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_1001 : check 15 [true,false,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_10010 safe_q6_10011

private theorem safe_q6_100 : check 15 [true,false,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_1000 safe_q6_1001

private theorem safe_q6_10100 : check 15 [true,false,true,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_101010 : check 15 [true,false,true,false,true,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_101011 : check 15 [true,false,true,false,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_10101 : check 15 [true,false,true,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_101010 safe_q6_101011

private theorem safe_q6_1010 : check 15 [true,false,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_10100 safe_q6_10101

private theorem safe_q6_101100 : check 15 [true,false,true,true,false,false] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_101101 : check 15 [true,false,true,true,false,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_10110 : check 15 [true,false,true,true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_101100 safe_q6_101101

private theorem safe_q6_10111 : check 15 [true,false,true,true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_1011 : check 15 [true,false,true,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_10110 safe_q6_10111

private theorem safe_q6_101 : check 15 [true,false,true] (seed q6) 0 0 true = true :=
  split_check safe_q6_1010 safe_q6_1011

private theorem safe_q6_10 : check 15 [true,false] (seed q6) 0 0 true = true :=
  split_check safe_q6_100 safe_q6_101

private theorem safe_q6_11 : check 15 [true,true] (seed q6) 0 0 true = true :=
  by decide +kernel

private theorem safe_q6_1 : check 15 [true] (seed q6) 0 0 true = true :=
  split_check safe_q6_10 safe_q6_11

theorem safe_q6 : check 15 [] (seed q6) 0 0 true = true :=
  split_check safe_q6_0 safe_q6_1

private theorem safe_p8_0000 : check 17 [false,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_000100 : check 17 [false,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_000101 : check 17 [false,false,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_00010 : check 17 [false,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_000100 safe_p8_000101

private theorem safe_p8_00011 : check 17 [false,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_0001 : check 17 [false,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_00010 safe_p8_00011

private theorem safe_p8_000 : check 17 [false,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_0000 safe_p8_0001

private theorem safe_p8_00100 : check 17 [false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_001010 : check 17 [false,false,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_001011 : check 17 [false,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_00101 : check 17 [false,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_001010 safe_p8_001011

private theorem safe_p8_0010 : check 17 [false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_00100 safe_p8_00101

private theorem safe_p8_001100 : check 17 [false,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_001101 : check 17 [false,false,true,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_00110 : check 17 [false,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_001100 safe_p8_001101

private theorem safe_p8_00111 : check 17 [false,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_0011 : check 17 [false,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_00110 safe_p8_00111

private theorem safe_p8_001 : check 17 [false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_0010 safe_p8_0011

private theorem safe_p8_00 : check 17 [false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_000 safe_p8_001

private theorem safe_p8_010 : check 17 [false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_011 : check 17 [false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_01 : check 17 [false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_010 safe_p8_011

private theorem safe_p8_0 : check 17 [false] (seed p8) 0 0 true = true :=
  split_check safe_p8_00 safe_p8_01

private theorem safe_p8_100000 : check 17 [true,false,false,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1000010 : check 17 [true,false,false,false,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1000011 : check 17 [true,false,false,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100001 : check 17 [true,false,false,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1000010 safe_p8_1000011

private theorem safe_p8_10000 : check 17 [true,false,false,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_100000 safe_p8_100001

private theorem safe_p8_10001 : check 17 [true,false,false,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1000 : check 17 [true,false,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10000 safe_p8_10001

private theorem safe_p8_100100 : check 17 [true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1001010 : check 17 [true,false,false,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100101100 : check 17 [true,false,false,true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1001011010 : check 17 [true,false,false,true,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1001011011 : check 17 [true,false,false,true,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100101101 : check 17 [true,false,false,true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1001011010 safe_p8_1001011011

private theorem safe_p8_10010110 : check 17 [true,false,false,true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_100101100 safe_p8_100101101

private theorem safe_p8_10010111 : check 17 [true,false,false,true,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1001011 : check 17 [true,false,false,true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10010110 safe_p8_10010111

private theorem safe_p8_100101 : check 17 [true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1001010 safe_p8_1001011

private theorem safe_p8_10010 : check 17 [true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_100100 safe_p8_100101

private theorem safe_p8_10011000 : check 17 [true,false,false,true,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100110010 : check 17 [true,false,false,true,true,false,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100110011 : check 17 [true,false,false,true,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10011001 : check 17 [true,false,false,true,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_100110010 safe_p8_100110011

private theorem safe_p8_1001100 : check 17 [true,false,false,true,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10011000 safe_p8_10011001

private theorem safe_p8_100110100 : check 17 [true,false,false,true,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_100110101 : check 17 [true,false,false,true,true,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10011010 : check 17 [true,false,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_100110100 safe_p8_100110101

private theorem safe_p8_10011011 : check 17 [true,false,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1001101 : check 17 [true,false,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10011010 safe_p8_10011011

private theorem safe_p8_100110 : check 17 [true,false,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1001100 safe_p8_1001101

private theorem safe_p8_100111 : check 17 [true,false,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10011 : check 17 [true,false,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_100110 safe_p8_100111

private theorem safe_p8_1001 : check 17 [true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10010 safe_p8_10011

private theorem safe_p8_100 : check 17 [true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1000 safe_p8_1001

private theorem safe_p8_101000 : check 17 [true,false,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10100100 : check 17 [true,false,true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101001010 : check 17 [true,false,true,false,false,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101001011 : check 17 [true,false,true,false,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10100101 : check 17 [true,false,true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_101001010 safe_p8_101001011

private theorem safe_p8_1010010 : check 17 [true,false,true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10100100 safe_p8_10100101

private theorem safe_p8_101001100 : check 17 [true,false,true,false,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101001101 : check 17 [true,false,true,false,false,true,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10100110 : check 17 [true,false,true,false,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101001100 safe_p8_101001101

private theorem safe_p8_10100111 : check 17 [true,false,true,false,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1010011 : check 17 [true,false,true,false,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10100110 safe_p8_10100111

private theorem safe_p8_101001 : check 17 [true,false,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1010010 safe_p8_1010011

private theorem safe_p8_10100 : check 17 [true,false,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101000 safe_p8_101001

private theorem safe_p8_10101000 : check 17 [true,false,true,false,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1010100100 : check 17 [true,false,true,false,true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1010100101 : check 17 [true,false,true,false,true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101010010 : check 17 [true,false,true,false,true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1010100100 safe_p8_1010100101

private theorem safe_p8_101010011 : check 17 [true,false,true,false,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10101001 : check 17 [true,false,true,false,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_101010010 safe_p8_101010011

private theorem safe_p8_1010100 : check 17 [true,false,true,false,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10101000 safe_p8_10101001

private theorem safe_p8_101010100 : check 17 [true,false,true,false,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101010101 : check 17 [true,false,true,false,true,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10101010 : check 17 [true,false,true,false,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101010100 safe_p8_101010101

private theorem safe_p8_10101011 : check 17 [true,false,true,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1010101 : check 17 [true,false,true,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10101010 safe_p8_10101011

private theorem safe_p8_101010 : check 17 [true,false,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1010100 safe_p8_1010101

private theorem safe_p8_10101100 : check 17 [true,false,true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10101101 : check 17 [true,false,true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1010110 : check 17 [true,false,true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10101100 safe_p8_10101101

private theorem safe_p8_1010111 : check 17 [true,false,true,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101011 : check 17 [true,false,true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1010110 safe_p8_1010111

private theorem safe_p8_10101 : check 17 [true,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_101010 safe_p8_101011

private theorem safe_p8_1010 : check 17 [true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10100 safe_p8_10101

private theorem safe_p8_1011000 : check 17 [true,false,true,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101100100 : check 17 [true,false,true,true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101100101 : check 17 [true,false,true,true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10110010 : check 17 [true,false,true,true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101100100 safe_p8_101100101

private theorem safe_p8_10110011 : check 17 [true,false,true,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1011001 : check 17 [true,false,true,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10110010 safe_p8_10110011

private theorem safe_p8_101100 : check 17 [true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1011000 safe_p8_1011001

private theorem safe_p8_10110100 : check 17 [true,false,true,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101101010 : check 17 [true,false,true,true,false,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101101011 : check 17 [true,false,true,true,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10110101 : check 17 [true,false,true,true,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_101101010 safe_p8_101101011

private theorem safe_p8_1011010 : check 17 [true,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_10110100 safe_p8_10110101

private theorem safe_p8_101101100 : check 17 [true,false,true,true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101101101 : check 17 [true,false,true,true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_10110110 : check 17 [true,false,true,true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101101100 safe_p8_101101101

private theorem safe_p8_10110111 : check 17 [true,false,true,true,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1011011 : check 17 [true,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10110110 safe_p8_10110111

private theorem safe_p8_101101 : check 17 [true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1011010 safe_p8_1011011

private theorem safe_p8_10110 : check 17 [true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_101100 safe_p8_101101

private theorem safe_p8_101110 : check 17 [true,false,true,true,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1011110 : check 17 [true,false,true,true,true,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1011111 : check 17 [true,false,true,true,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_101111 : check 17 [true,false,true,true,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1011110 safe_p8_1011111

private theorem safe_p8_10111 : check 17 [true,false,true,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_101110 safe_p8_101111

private theorem safe_p8_1011 : check 17 [true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10110 safe_p8_10111

private theorem safe_p8_101 : check 17 [true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1010 safe_p8_1011

private theorem safe_p8_10 : check 17 [true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_100 safe_p8_101

private theorem safe_p8_11000 : check 17 [true,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11001000 : check 17 [true,true,false,false,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1100100100 : check 17 [true,true,false,false,true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1100100101 : check 17 [true,true,false,false,true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110010010 : check 17 [true,true,false,false,true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1100100100 safe_p8_1100100101

private theorem safe_p8_110010011 : check 17 [true,true,false,false,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11001001 : check 17 [true,true,false,false,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110010010 safe_p8_110010011

private theorem safe_p8_1100100 : check 17 [true,true,false,false,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_11001000 safe_p8_11001001

private theorem safe_p8_110010100 : check 17 [true,true,false,false,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110010101 : check 17 [true,true,false,false,true,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11001010 : check 17 [true,true,false,false,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_110010100 safe_p8_110010101

private theorem safe_p8_11001011 : check 17 [true,true,false,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1100101 : check 17 [true,true,false,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_11001010 safe_p8_11001011

private theorem safe_p8_110010 : check 17 [true,true,false,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1100100 safe_p8_1100101

private theorem safe_p8_11001100 : check 17 [true,true,false,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110011010 : check 17 [true,true,false,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110011011 : check 17 [true,true,false,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11001101 : check 17 [true,true,false,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110011010 safe_p8_110011011

private theorem safe_p8_1100110 : check 17 [true,true,false,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_11001100 safe_p8_11001101

private theorem safe_p8_1100111 : check 17 [true,true,false,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110011 : check 17 [true,true,false,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1100110 safe_p8_1100111

private theorem safe_p8_11001 : check 17 [true,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110010 safe_p8_110011

private theorem safe_p8_1100 : check 17 [true,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_11000 safe_p8_11001

private theorem safe_p8_1101000 : check 17 [true,true,false,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11010010 : check 17 [true,true,false,true,false,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11010011 : check 17 [true,true,false,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1101001 : check 17 [true,true,false,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_11010010 safe_p8_11010011

private theorem safe_p8_110100 : check 17 [true,true,false,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1101000 safe_p8_1101001

private theorem safe_p8_11010100 : check 17 [true,true,false,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110101010 : check 17 [true,true,false,true,false,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110101011 : check 17 [true,true,false,true,false,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11010101 : check 17 [true,true,false,true,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110101010 safe_p8_110101011

private theorem safe_p8_1101010 : check 17 [true,true,false,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_11010100 safe_p8_11010101

private theorem safe_p8_110101100 : check 17 [true,true,false,true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1101011010 : check 17 [true,true,false,true,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1101011011 : check 17 [true,true,false,true,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110101101 : check 17 [true,true,false,true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1101011010 safe_p8_1101011011

private theorem safe_p8_11010110 : check 17 [true,true,false,true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_110101100 safe_p8_110101101

private theorem safe_p8_11010111 : check 17 [true,true,false,true,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1101011 : check 17 [true,true,false,true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_11010110 safe_p8_11010111

private theorem safe_p8_110101 : check 17 [true,true,false,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_1101010 safe_p8_1101011

private theorem safe_p8_11010 : check 17 [true,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_110100 safe_p8_110101

private theorem safe_p8_11011000 : check 17 [true,true,false,true,true,false,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110110010 : check 17 [true,true,false,true,true,false,false,true,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110110011 : check 17 [true,true,false,true,true,false,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11011001 : check 17 [true,true,false,true,true,false,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110110010 safe_p8_110110011

private theorem safe_p8_1101100 : check 17 [true,true,false,true,true,false,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_11011000 safe_p8_11011001

private theorem safe_p8_110110100 : check 17 [true,true,false,true,true,false,true,false,false] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_110110101 : check 17 [true,true,false,true,true,false,true,false,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11011010 : check 17 [true,true,false,true,true,false,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_110110100 safe_p8_110110101

private theorem safe_p8_11011011 : check 17 [true,true,false,true,true,false,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_1101101 : check 17 [true,true,false,true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_11011010 safe_p8_11011011

private theorem safe_p8_110110 : check 17 [true,true,false,true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1101100 safe_p8_1101101

private theorem safe_p8_110111 : check 17 [true,true,false,true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11011 : check 17 [true,true,false,true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110110 safe_p8_110111

private theorem safe_p8_1101 : check 17 [true,true,false,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_11010 safe_p8_11011

private theorem safe_p8_110 : check 17 [true,true,false] (seed p8) 0 0 true = true :=
  split_check safe_p8_1100 safe_p8_1101

private theorem safe_p8_111 : check 17 [true,true,true] (seed p8) 0 0 true = true :=
  by decide +kernel

private theorem safe_p8_11 : check 17 [true,true] (seed p8) 0 0 true = true :=
  split_check safe_p8_110 safe_p8_111

private theorem safe_p8_1 : check 17 [true] (seed p8) 0 0 true = true :=
  split_check safe_p8_10 safe_p8_11

theorem safe_p8 : check 17 [] (seed p8) 0 0 true = true :=
  split_check safe_p8_0 safe_p8_1

private theorem safe_p10_000 : check 19 [false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_00100 : check 19 [false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_00101 : check 19 [false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_0010 : check 19 [false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_00100 safe_p10_00101

private theorem safe_p10_0011 : check 19 [false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_001 : check 19 [false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_0010 safe_p10_0011

private theorem safe_p10_00 : check 19 [false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_000 safe_p10_001

private theorem safe_p10_0100 : check 19 [false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_0101 : check 19 [false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_010 : check 19 [false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_0100 safe_p10_0101

private theorem safe_p10_011 : check 19 [false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_01 : check 19 [false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_010 safe_p10_011

private theorem safe_p10_0 : check 19 [false] (seed p10) 0 0 true = true :=
  split_check safe_p10_00 safe_p10_01

private theorem safe_p10_1000000 : check 19 [true,false,false,false,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000001000 : check 19 [true,false,false,false,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000001001 : check 19 [true,false,false,false,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100000100 : check 19 [true,false,false,false,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000001000 safe_p10_1000001001

private theorem safe_p10_1000001010 : check 19 [true,false,false,false,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000001011 : check 19 [true,false,false,false,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100000101 : check 19 [true,false,false,false,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000001010 safe_p10_1000001011

private theorem safe_p10_10000010 : check 19 [true,false,false,false,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100000100 safe_p10_100000101

private theorem safe_p10_10000011 : check 19 [true,false,false,false,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000001 : check 19 [true,false,false,false,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10000010 safe_p10_10000011

private theorem safe_p10_100000 : check 19 [true,false,false,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000000 safe_p10_1000001

private theorem safe_p10_100001000 : check 19 [true,false,false,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100001001 : check 19 [true,false,false,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10000100 : check 19 [true,false,false,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100001000 safe_p10_100001001

private theorem safe_p10_1000010100 : check 19 [true,false,false,false,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000010101 : check 19 [true,false,false,false,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100001010 : check 19 [true,false,false,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000010100 safe_p10_1000010101

private theorem safe_p10_10000101100 : check 19 [true,false,false,false,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10000101101 : check 19 [true,false,false,false,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000010110 : check 19 [true,false,false,false,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10000101100 safe_p10_10000101101

private theorem safe_p10_1000010111 : check 19 [true,false,false,false,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100001011 : check 19 [true,false,false,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000010110 safe_p10_1000010111

private theorem safe_p10_10000101 : check 19 [true,false,false,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100001010 safe_p10_100001011

private theorem safe_p10_1000010 : check 19 [true,false,false,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10000100 safe_p10_10000101

private theorem safe_p10_10000110 : check 19 [true,false,false,false,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100001110 : check 19 [true,false,false,false,false,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100001111 : check 19 [true,false,false,false,false,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10000111 : check 19 [true,false,false,false,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100001110 safe_p10_100001111

private theorem safe_p10_1000011 : check 19 [true,false,false,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10000110 safe_p10_10000111

private theorem safe_p10_100001 : check 19 [true,false,false,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000010 safe_p10_1000011

private theorem safe_p10_10000 : check 19 [true,false,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100000 safe_p10_100001

private theorem safe_p10_1000100 : check 19 [true,false,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1000101 : check 19 [true,false,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100010 : check 19 [true,false,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000100 safe_p10_1000101

private theorem safe_p10_100011 : check 19 [true,false,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10001 : check 19 [true,false,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100010 safe_p10_100011

private theorem safe_p10_1000 : check 19 [true,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10000 safe_p10_10001

private theorem safe_p10_1001000 : check 19 [true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100100100 : check 19 [true,false,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100100101 : check 19 [true,false,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10010010 : check 19 [true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100100100 safe_p10_100100101

private theorem safe_p10_10010011 : check 19 [true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001001 : check 19 [true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10010010 safe_p10_10010011

private theorem safe_p10_100100 : check 19 [true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001000 safe_p10_1001001

private theorem safe_p10_100101 : check 19 [true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10010 : check 19 [true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100100 safe_p10_100101

private theorem safe_p10_10011000 : check 19 [true,false,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110010 : check 19 [true,false,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011001100 : check 19 [true,false,false,true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001100110100 : check 19 [true,false,false,true,true,false,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001100110101 : check 19 [true,false,false,true,true,false,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110011010 : check 19 [true,false,false,true,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001100110100 safe_p10_1001100110101

private theorem safe_p10_100110011011 : check 19 [true,false,false,true,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011001101 : check 19 [true,false,false,true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110011010 safe_p10_100110011011

private theorem safe_p10_1001100110 : check 19 [true,false,false,true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011001100 safe_p10_10011001101

private theorem safe_p10_1001100111 : check 19 [true,false,false,true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110011 : check 19 [true,false,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001100110 safe_p10_1001100111

private theorem safe_p10_10011001 : check 19 [true,false,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110010 safe_p10_100110011

private theorem safe_p10_1001100 : check 19 [true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011000 safe_p10_10011001

private theorem safe_p10_1001101000 : check 19 [true,false,false,true,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011010010 : check 19 [true,false,false,true,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101001100 : check 19 [true,false,false,true,true,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101001101 : check 19 [true,false,false,true,true,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110100110 : check 19 [true,false,false,true,true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101001100 safe_p10_1001101001101

private theorem safe_p10_100110100111 : check 19 [true,false,false,true,true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011010011 : check 19 [true,false,false,true,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110100110 safe_p10_100110100111

private theorem safe_p10_1001101001 : check 19 [true,false,false,true,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011010010 safe_p10_10011010011

private theorem safe_p10_100110100 : check 19 [true,false,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101000 safe_p10_1001101001

private theorem safe_p10_100110101000 : check 19 [true,false,false,true,true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101010010 : check 19 [true,false,false,true,true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101010011 : check 19 [true,false,false,true,true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110101001 : check 19 [true,false,false,true,true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101010010 safe_p10_1001101010011

private theorem safe_p10_10011010100 : check 19 [true,false,false,true,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110101000 safe_p10_100110101001

private theorem safe_p10_1001101010100 : check 19 [true,false,false,true,true,false,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101010101 : check 19 [true,false,false,true,true,false,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110101010 : check 19 [true,false,false,true,true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101010100 safe_p10_1001101010101

private theorem safe_p10_100110101011 : check 19 [true,false,false,true,true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011010101 : check 19 [true,false,false,true,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110101010 safe_p10_100110101011

private theorem safe_p10_1001101010 : check 19 [true,false,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011010100 safe_p10_10011010101

private theorem safe_p10_10011010110 : check 19 [true,false,false,true,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011010111 : check 19 [true,false,false,true,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101011 : check 19 [true,false,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011010110 safe_p10_10011010111

private theorem safe_p10_100110101 : check 19 [true,false,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101010 safe_p10_1001101011

private theorem safe_p10_10011010 : check 19 [true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110100 safe_p10_100110101

private theorem safe_p10_10011011000 : check 19 [true,false,false,true,true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011011001 : check 19 [true,false,false,true,true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001101100 : check 19 [true,false,false,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011011000 safe_p10_10011011001

private theorem safe_p10_1001101101 : check 19 [true,false,false,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100110110 : check 19 [true,false,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001101100 safe_p10_1001101101

private theorem safe_p10_100110111 : check 19 [true,false,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011011 : check 19 [true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110110 safe_p10_100110111

private theorem safe_p10_1001101 : check 19 [true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011010 safe_p10_10011011

private theorem safe_p10_100110 : check 19 [true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001100 safe_p10_1001101

private theorem safe_p10_10011100 : check 19 [true,false,false,true,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10011101 : check 19 [true,false,false,true,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1001110 : check 19 [true,false,false,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10011100 safe_p10_10011101

private theorem safe_p10_1001111 : check 19 [true,false,false,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_100111 : check 19 [true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1001110 safe_p10_1001111

private theorem safe_p10_10011 : check 19 [true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_100110 safe_p10_100111

private theorem safe_p10_1001 : check 19 [true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10010 safe_p10_10011

private theorem safe_p10_100 : check 19 [true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1000 safe_p10_1001

private theorem safe_p10_10100000 : check 19 [true,false,true,false,false,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101000010 : check 19 [true,false,true,false,false,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101000011 : check 19 [true,false,true,false,false,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100001 : check 19 [true,false,true,false,false,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101000010 safe_p10_101000011

private theorem safe_p10_1010000 : check 19 [true,false,true,false,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100000 safe_p10_10100001

private theorem safe_p10_1010001 : check 19 [true,false,true,false,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101000 : check 19 [true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010000 safe_p10_1010001

private theorem safe_p10_10100100000 : check 19 [true,false,true,false,false,true,false,false,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100100001 : check 19 [true,false,true,false,false,true,false,false,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010010000 : check 19 [true,false,true,false,false,true,false,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100100000 safe_p10_10100100001

private theorem safe_p10_1010010001 : check 19 [true,false,true,false,false,true,false,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001000 : check 19 [true,false,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010010000 safe_p10_1010010001

private theorem safe_p10_101001001 : check 19 [true,false,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100100 : check 19 [true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001000 safe_p10_101001001

private theorem safe_p10_101001010 : check 19 [true,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100101100 : check 19 [true,false,true,false,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010010110100 : check 19 [true,false,true,false,false,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010010110101 : check 19 [true,false,true,false,false,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001011010 : check 19 [true,false,true,false,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010010110100 safe_p10_1010010110101

private theorem safe_p10_101001011011 : check 19 [true,false,true,false,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100101101 : check 19 [true,false,true,false,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001011010 safe_p10_101001011011

private theorem safe_p10_1010010110 : check 19 [true,false,true,false,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100101100 safe_p10_10100101101

private theorem safe_p10_1010010111 : check 19 [true,false,true,false,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001011 : check 19 [true,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010010110 safe_p10_1010010111

private theorem safe_p10_10100101 : check 19 [true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001010 safe_p10_101001011

private theorem safe_p10_1010010 : check 19 [true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100100 safe_p10_10100101

private theorem safe_p10_1010011000 : check 19 [true,false,true,false,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001100100 : check 19 [true,false,true,false,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001100101 : check 19 [true,false,true,false,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100110010 : check 19 [true,false,true,false,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001100100 safe_p10_101001100101

private theorem safe_p10_1010011001100 : check 19 [true,false,true,false,false,true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011001101 : check 19 [true,false,true,false,false,true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001100110 : check 19 [true,false,true,false,false,true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010011001100 safe_p10_1010011001101

private theorem safe_p10_101001100111 : check 19 [true,false,true,false,false,true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100110011 : check 19 [true,false,true,false,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001100110 safe_p10_101001100111

private theorem safe_p10_1010011001 : check 19 [true,false,true,false,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100110010 safe_p10_10100110011

private theorem safe_p10_101001100 : check 19 [true,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010011000 safe_p10_1010011001

private theorem safe_p10_101001101000 : check 19 [true,false,true,false,false,true,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011010010 : check 19 [true,false,true,false,false,true,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011010011 : check 19 [true,false,true,false,false,true,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001101001 : check 19 [true,false,true,false,false,true,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010011010010 safe_p10_1010011010011

private theorem safe_p10_10100110100 : check 19 [true,false,true,false,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001101000 safe_p10_101001101001

private theorem safe_p10_1010011010100 : check 19 [true,false,true,false,false,true,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011010101 : check 19 [true,false,true,false,false,true,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101001101010 : check 19 [true,false,true,false,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010011010100 safe_p10_1010011010101

private theorem safe_p10_101001101011 : check 19 [true,false,true,false,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100110101 : check 19 [true,false,true,false,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001101010 safe_p10_101001101011

private theorem safe_p10_1010011010 : check 19 [true,false,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100110100 safe_p10_10100110101

private theorem safe_p10_10100110110 : check 19 [true,false,true,false,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10100110111 : check 19 [true,false,true,false,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011011 : check 19 [true,false,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100110110 safe_p10_10100110111

private theorem safe_p10_101001101 : check 19 [true,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010011010 safe_p10_1010011011

private theorem safe_p10_10100110 : check 19 [true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101001100 safe_p10_101001101

private theorem safe_p10_10100111 : check 19 [true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010011 : check 19 [true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100110 safe_p10_10100111

private theorem safe_p10_101001 : check 19 [true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010010 safe_p10_1010011

private theorem safe_p10_10100 : check 19 [true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101000 safe_p10_101001

private theorem safe_p10_10101000 : check 19 [true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010100100 : check 19 [true,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010010100 : check 19 [true,false,true,false,true,false,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010010101 : check 19 [true,false,true,false,true,false,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101001010 : check 19 [true,false,true,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010010100 safe_p10_101010010101

private theorem safe_p10_1010100101100 : check 19 [true,false,true,false,true,false,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010100101101 : check 19 [true,false,true,false,true,false,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010010110 : check 19 [true,false,true,false,true,false,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100101100 safe_p10_1010100101101

private theorem safe_p10_101010010111 : check 19 [true,false,true,false,true,false,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101001011 : check 19 [true,false,true,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010010110 safe_p10_101010010111

private theorem safe_p10_1010100101 : check 19 [true,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101001010 safe_p10_10101001011

private theorem safe_p10_101010010 : check 19 [true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100100 safe_p10_1010100101

private theorem safe_p10_101010011000 : check 19 [true,false,true,false,true,false,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010100110010 : check 19 [true,false,true,false,true,false,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010100110011 : check 19 [true,false,true,false,true,false,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010011001 : check 19 [true,false,true,false,true,false,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100110010 safe_p10_1010100110011

private theorem safe_p10_10101001100 : check 19 [true,false,true,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010011000 safe_p10_101010011001

private theorem safe_p10_1010100110100 : check 19 [true,false,true,false,true,false,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010100110101 : check 19 [true,false,true,false,true,false,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010011010 : check 19 [true,false,true,false,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100110100 safe_p10_1010100110101

private theorem safe_p10_101010011011 : check 19 [true,false,true,false,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101001101 : check 19 [true,false,true,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010011010 safe_p10_101010011011

private theorem safe_p10_1010100110 : check 19 [true,false,true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101001100 safe_p10_10101001101

private theorem safe_p10_1010100111 : check 19 [true,false,true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010011 : check 19 [true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100110 safe_p10_1010100111

private theorem safe_p10_10101001 : check 19 [true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010010 safe_p10_101010011

private theorem safe_p10_1010100 : check 19 [true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101000 safe_p10_10101001

private theorem safe_p10_1010101000 : check 19 [true,false,true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010100100 : check 19 [true,false,true,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101001010 : check 19 [true,false,true,false,true,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101001011 : check 19 [true,false,true,false,true,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010100101 : check 19 [true,false,true,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101001010 safe_p10_1010101001011

private theorem safe_p10_10101010010 : check 19 [true,false,true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010100100 safe_p10_101010100101

private theorem safe_p10_1010101001100 : check 19 [true,false,true,false,true,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101001101 : check 19 [true,false,true,false,true,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010100110 : check 19 [true,false,true,false,true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101001100 safe_p10_1010101001101

private theorem safe_p10_101010100111 : check 19 [true,false,true,false,true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101010011 : check 19 [true,false,true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010100110 safe_p10_101010100111

private theorem safe_p10_1010101001 : check 19 [true,false,true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101010010 safe_p10_10101010011

private theorem safe_p10_101010100 : check 19 [true,false,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101000 safe_p10_1010101001

private theorem safe_p10_101010101000 : check 19 [true,false,true,false,true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101010100100 : check 19 [true,false,true,false,true,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101010100101 : check 19 [true,false,true,false,true,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101010010 : check 19 [true,false,true,false,true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101010100100 safe_p10_10101010100101

private theorem safe_p10_1010101010011 : check 19 [true,false,true,false,true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010101001 : check 19 [true,false,true,false,true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101010010 safe_p10_1010101010011

private theorem safe_p10_10101010100 : check 19 [true,false,true,false,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010101000 safe_p10_101010101001

private theorem safe_p10_10101010101 : check 19 [true,false,true,false,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101010 : check 19 [true,false,true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101010100 safe_p10_10101010101

private theorem safe_p10_1010101011 : check 19 [true,false,true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010101 : check 19 [true,false,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101010 safe_p10_1010101011

private theorem safe_p10_10101010 : check 19 [true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010100 safe_p10_101010101

private theorem safe_p10_1010101100 : check 19 [true,false,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101101 : check 19 [true,false,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101010110 : check 19 [true,false,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101100 safe_p10_1010101101

private theorem safe_p10_1010101110 : check 19 [true,false,true,false,true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101011110 : check 19 [true,false,true,false,true,false,true,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101011111 : check 19 [true,false,true,false,true,false,true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010101111 : check 19 [true,false,true,false,true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101011110 safe_p10_10101011111

private theorem safe_p10_101010111 : check 19 [true,false,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010101110 safe_p10_1010101111

private theorem safe_p10_10101011 : check 19 [true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010110 safe_p10_101010111

private theorem safe_p10_1010101 : check 19 [true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101010 safe_p10_10101011

private theorem safe_p10_101010 : check 19 [true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010100 safe_p10_1010101

private theorem safe_p10_101011000 : check 19 [true,false,true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011001000 : check 19 [true,false,true,false,true,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010110010010 : check 19 [true,false,true,false,true,true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010110010011 : check 19 [true,false,true,false,true,true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011001001 : check 19 [true,false,true,false,true,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010110010010 safe_p10_1010110010011

private theorem safe_p10_10101100100 : check 19 [true,false,true,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101011001000 safe_p10_101011001001

private theorem safe_p10_10101100101 : check 19 [true,false,true,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010110010 : check 19 [true,false,true,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101100100 safe_p10_10101100101

private theorem safe_p10_1010110011 : check 19 [true,false,true,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011001 : check 19 [true,false,true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010110010 safe_p10_1010110011

private theorem safe_p10_10101100 : check 19 [true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101011000 safe_p10_101011001

private theorem safe_p10_1010110100 : check 19 [true,false,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101101010 : check 19 [true,false,true,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101101011 : check 19 [true,false,true,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010110101 : check 19 [true,false,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101101010 safe_p10_10101101011

private theorem safe_p10_101011010 : check 19 [true,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010110100 safe_p10_1010110101

private theorem safe_p10_10101101100 : check 19 [true,false,true,false,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101101101 : check 19 [true,false,true,false,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010110110 : check 19 [true,false,true,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101101100 safe_p10_10101101101

private theorem safe_p10_1010110111 : check 19 [true,false,true,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011011 : check 19 [true,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010110110 safe_p10_1010110111

private theorem safe_p10_10101101 : check 19 [true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101011010 safe_p10_101011011

private theorem safe_p10_1010110 : check 19 [true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101100 safe_p10_10101101

private theorem safe_p10_10101110 : check 19 [true,false,true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011110 : check 19 [true,false,true,false,true,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101111100 : check 19 [true,false,true,false,true,true,true,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10101111101 : check 19 [true,false,true,false,true,true,true,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1010111110 : check 19 [true,false,true,false,true,true,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101111100 safe_p10_10101111101

private theorem safe_p10_1010111111 : check 19 [true,false,true,false,true,true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101011111 : check 19 [true,false,true,false,true,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010111110 safe_p10_1010111111

private theorem safe_p10_10101111 : check 19 [true,false,true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101011110 safe_p10_101011111

private theorem safe_p10_1010111 : check 19 [true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10101110 safe_p10_10101111

private theorem safe_p10_101011 : check 19 [true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010110 safe_p10_1010111

private theorem safe_p10_10101 : check 19 [true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101010 safe_p10_101011

private theorem safe_p10_1010 : check 19 [true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10100 safe_p10_10101

private theorem safe_p10_1011000 : check 19 [true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001000 : check 19 [true,false,true,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101100100100 : check 19 [true,false,true,true,false,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001001010 : check 19 [true,false,true,true,false,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001001011 : check 19 [true,false,true,true,false,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101100100101 : check 19 [true,false,true,true,false,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011001001010 safe_p10_1011001001011

private theorem safe_p10_10110010010 : check 19 [true,false,true,true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101100100100 safe_p10_101100100101

private theorem safe_p10_10110010011 : check 19 [true,false,true,true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001001 : check 19 [true,false,true,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110010010 safe_p10_10110010011

private theorem safe_p10_101100100 : check 19 [true,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011001000 safe_p10_1011001001

private theorem safe_p10_101100101000 : check 19 [true,false,true,true,false,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110010100100 : check 19 [true,false,true,true,false,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110010100101 : check 19 [true,false,true,true,false,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001010010 : check 19 [true,false,true,true,false,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110010100100 safe_p10_10110010100101

private theorem safe_p10_1011001010011 : check 19 [true,false,true,true,false,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101100101001 : check 19 [true,false,true,true,false,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011001010010 safe_p10_1011001010011

private theorem safe_p10_10110010100 : check 19 [true,false,true,true,false,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101100101000 safe_p10_101100101001

private theorem safe_p10_10110010101 : check 19 [true,false,true,true,false,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001010 : check 19 [true,false,true,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110010100 safe_p10_10110010101

private theorem safe_p10_1011001011 : check 19 [true,false,true,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101100101 : check 19 [true,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011001010 safe_p10_1011001011

private theorem safe_p10_10110010 : check 19 [true,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101100100 safe_p10_101100101

private theorem safe_p10_1011001100 : check 19 [true,false,true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011001101 : check 19 [true,false,true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101100110 : check 19 [true,false,true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011001100 safe_p10_1011001101

private theorem safe_p10_101100111 : check 19 [true,false,true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110011 : check 19 [true,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101100110 safe_p10_101100111

private theorem safe_p10_1011001 : check 19 [true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110010 safe_p10_10110011

private theorem safe_p10_101100 : check 19 [true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011000 safe_p10_1011001

private theorem safe_p10_101101000 : check 19 [true,false,true,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110100100 : check 19 [true,false,true,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110100101 : check 19 [true,false,true,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011010010 : check 19 [true,false,true,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110100100 safe_p10_10110100101

private theorem safe_p10_1011010011 : check 19 [true,false,true,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101001 : check 19 [true,false,true,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010010 safe_p10_1011010011

private theorem safe_p10_10110100 : check 19 [true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101000 safe_p10_101101001

private theorem safe_p10_1011010100 : check 19 [true,false,true,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110101010 : check 19 [true,false,true,true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011010101100 : check 19 [true,false,true,true,false,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011010101101 : check 19 [true,false,true,true,false,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101010110 : check 19 [true,false,true,true,false,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010101100 safe_p10_1011010101101

private theorem safe_p10_101101010111 : check 19 [true,false,true,true,false,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110101011 : check 19 [true,false,true,true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101010110 safe_p10_101101010111

private theorem safe_p10_1011010101 : check 19 [true,false,true,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110101010 safe_p10_10110101011

private theorem safe_p10_101101010 : check 19 [true,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010100 safe_p10_1011010101

private theorem safe_p10_10110101100 : check 19 [true,false,true,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011010110100 : check 19 [true,false,true,true,false,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011010110101 : check 19 [true,false,true,true,false,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101011010 : check 19 [true,false,true,true,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010110100 safe_p10_1011010110101

private theorem safe_p10_101101011011 : check 19 [true,false,true,true,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110101101 : check 19 [true,false,true,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101011010 safe_p10_101101011011

private theorem safe_p10_1011010110 : check 19 [true,false,true,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110101100 safe_p10_10110101101

private theorem safe_p10_1011010111 : check 19 [true,false,true,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101011 : check 19 [true,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010110 safe_p10_1011010111

private theorem safe_p10_10110101 : check 19 [true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101010 safe_p10_101101011

private theorem safe_p10_1011010 : check 19 [true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110100 safe_p10_10110101

private theorem safe_p10_1011011000 : check 19 [true,false,true,true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101100100 : check 19 [true,false,true,true,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101100101 : check 19 [true,false,true,true,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110110010 : check 19 [true,false,true,true,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101100100 safe_p10_101101100101

private theorem safe_p10_1011011001100 : check 19 [true,false,true,true,false,true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011011001101 : check 19 [true,false,true,true,false,true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101100110 : check 19 [true,false,true,true,false,true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011011001100 safe_p10_1011011001101

private theorem safe_p10_101101100111 : check 19 [true,false,true,true,false,true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110110011 : check 19 [true,false,true,true,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101100110 safe_p10_101101100111

private theorem safe_p10_1011011001 : check 19 [true,false,true,true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110110010 safe_p10_10110110011

private theorem safe_p10_101101100 : check 19 [true,false,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011011000 safe_p10_1011011001

private theorem safe_p10_1011011010 : check 19 [true,false,true,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110110110 : check 19 [true,false,true,true,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110110111 : check 19 [true,false,true,true,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011011011 : check 19 [true,false,true,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110110110 safe_p10_10110110111

private theorem safe_p10_101101101 : check 19 [true,false,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011011010 safe_p10_1011011011

private theorem safe_p10_10110110 : check 19 [true,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101100 safe_p10_101101101

private theorem safe_p10_101101110 : check 19 [true,false,true,true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101101111 : check 19 [true,false,true,true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10110111 : check 19 [true,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101101110 safe_p10_101101111

private theorem safe_p10_1011011 : check 19 [true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110110 safe_p10_10110111

private theorem safe_p10_101101 : check 19 [true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011010 safe_p10_1011011

private theorem safe_p10_10110 : check 19 [true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101100 safe_p10_101101

private theorem safe_p10_1011100 : check 19 [true,false,true,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011101 : check 19 [true,false,true,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101110 : check 19 [true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011100 safe_p10_1011101

private theorem safe_p10_1011110 : check 19 [true,false,true,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101111100 : check 19 [true,false,true,true,true,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10111110100 : check 19 [true,false,true,true,true,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_10111110101 : check 19 [true,false,true,true,true,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011111010 : check 19 [true,false,true,true,true,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_10111110100 safe_p10_10111110101

private theorem safe_p10_1011111011 : check 19 [true,false,true,true,true,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_101111101 : check 19 [true,false,true,true,true,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011111010 safe_p10_1011111011

private theorem safe_p10_10111110 : check 19 [true,false,true,true,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_101111100 safe_p10_101111101

private theorem safe_p10_10111111 : check 19 [true,false,true,true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1011111 : check 19 [true,false,true,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10111110 safe_p10_10111111

private theorem safe_p10_101111 : check 19 [true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1011110 safe_p10_1011111

private theorem safe_p10_10111 : check 19 [true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_101110 safe_p10_101111

private theorem safe_p10_1011 : check 19 [true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10110 safe_p10_10111

private theorem safe_p10_101 : check 19 [true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1010 safe_p10_1011

private theorem safe_p10_10 : check 19 [true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_100 safe_p10_101

private theorem safe_p10_11000 : check 19 [true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001000 : check 19 [true,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100100100 : check 19 [true,true,false,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001001010 : check 19 [true,true,false,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100100101100 : check 19 [true,true,false,false,true,false,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100100101101 : check 19 [true,true,false,false,true,false,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010010110 : check 19 [true,true,false,false,true,false,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100100101100 safe_p10_1100100101101

private theorem safe_p10_110010010111 : check 19 [true,true,false,false,true,false,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001001011 : check 19 [true,true,false,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010010110 safe_p10_110010010111

private theorem safe_p10_1100100101 : check 19 [true,true,false,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001001010 safe_p10_11001001011

private theorem safe_p10_110010010 : check 19 [true,true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100100100 safe_p10_1100100101

private theorem safe_p10_110010011000 : check 19 [true,true,false,false,true,false,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100100110010 : check 19 [true,true,false,false,true,false,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100100110011 : check 19 [true,true,false,false,true,false,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010011001 : check 19 [true,true,false,false,true,false,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100100110010 safe_p10_1100100110011

private theorem safe_p10_11001001100 : check 19 [true,true,false,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010011000 safe_p10_110010011001

private theorem safe_p10_110010011010 : check 19 [true,true,false,false,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010011011 : check 19 [true,true,false,false,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001001101 : check 19 [true,true,false,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010011010 safe_p10_110010011011

private theorem safe_p10_1100100110 : check 19 [true,true,false,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001001100 safe_p10_11001001101

private theorem safe_p10_1100100111 : check 19 [true,true,false,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010011 : check 19 [true,true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100100110 safe_p10_1100100111

private theorem safe_p10_11001001 : check 19 [true,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010010 safe_p10_110010011

private theorem safe_p10_1100100 : check 19 [true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001000 safe_p10_11001001

private theorem safe_p10_1100101000 : check 19 [true,true,false,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010100100 : check 19 [true,true,false,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101001010 : check 19 [true,true,false,false,true,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101001011 : check 19 [true,true,false,false,true,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010100101 : check 19 [true,true,false,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101001010 safe_p10_1100101001011

private theorem safe_p10_11001010010 : check 19 [true,true,false,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010100100 safe_p10_110010100101

private theorem safe_p10_110010100110 : check 19 [true,true,false,false,true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010100111 : check 19 [true,true,false,false,true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001010011 : check 19 [true,true,false,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010100110 safe_p10_110010100111

private theorem safe_p10_1100101001 : check 19 [true,true,false,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001010010 safe_p10_11001010011

private theorem safe_p10_110010100 : check 19 [true,true,false,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101000 safe_p10_1100101001

private theorem safe_p10_110010101000 : check 19 [true,true,false,false,true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001010100100 : check 19 [true,true,false,false,true,false,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001010100101 : check 19 [true,true,false,false,true,false,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101010010 : check 19 [true,true,false,false,true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001010100100 safe_p10_11001010100101

private theorem safe_p10_1100101010011 : check 19 [true,true,false,false,true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010101001 : check 19 [true,true,false,false,true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101010010 safe_p10_1100101010011

private theorem safe_p10_11001010100 : check 19 [true,true,false,false,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010101000 safe_p10_110010101001

private theorem safe_p10_11001010101 : check 19 [true,true,false,false,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101010 : check 19 [true,true,false,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001010100 safe_p10_11001010101

private theorem safe_p10_1100101011 : check 19 [true,true,false,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010101 : check 19 [true,true,false,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101010 safe_p10_1100101011

private theorem safe_p10_11001010 : check 19 [true,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010100 safe_p10_110010101

private theorem safe_p10_1100101100 : check 19 [true,true,false,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101101 : check 19 [true,true,false,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110010110 : check 19 [true,true,false,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101100 safe_p10_1100101101

private theorem safe_p10_1100101110 : check 19 [true,true,false,false,true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001011110 : check 19 [true,true,false,false,true,false,true,true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001011111 : check 19 [true,true,false,false,true,false,true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100101111 : check 19 [true,true,false,false,true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001011110 safe_p10_11001011111

private theorem safe_p10_110010111 : check 19 [true,true,false,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100101110 safe_p10_1100101111

private theorem safe_p10_11001011 : check 19 [true,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010110 safe_p10_110010111

private theorem safe_p10_1100101 : check 19 [true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001010 safe_p10_11001011

private theorem safe_p10_110010 : check 19 [true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100100 safe_p10_1100101

private theorem safe_p10_110011000 : check 19 [true,true,false,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011001000 : check 19 [true,true,false,false,true,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110010010 : check 19 [true,true,false,false,true,true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110010011 : check 19 [true,true,false,false,true,true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011001001 : check 19 [true,true,false,false,true,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110010010 safe_p10_1100110010011

private theorem safe_p10_11001100100 : check 19 [true,true,false,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110011001000 safe_p10_110011001001

private theorem safe_p10_11001100101 : check 19 [true,true,false,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110010 : check 19 [true,true,false,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001100100 safe_p10_11001100101

private theorem safe_p10_1100110011 : check 19 [true,true,false,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011001 : check 19 [true,true,false,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110010 safe_p10_1100110011

private theorem safe_p10_11001100 : check 19 [true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110011000 safe_p10_110011001

private theorem safe_p10_1100110100 : check 19 [true,true,false,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001101010 : check 19 [true,true,false,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110101100 : check 19 [true,true,false,false,true,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110101101 : check 19 [true,true,false,false,true,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011010110 : check 19 [true,true,false,false,true,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110101100 safe_p10_1100110101101

private theorem safe_p10_110011010111 : check 19 [true,true,false,false,true,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001101011 : check 19 [true,true,false,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110011010110 safe_p10_110011010111

private theorem safe_p10_1100110101 : check 19 [true,true,false,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001101010 safe_p10_11001101011

private theorem safe_p10_110011010 : check 19 [true,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110100 safe_p10_1100110101

private theorem safe_p10_11001101100 : check 19 [true,true,false,false,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110110100 : check 19 [true,true,false,false,true,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1100110110101 : check 19 [true,true,false,false,true,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011011010 : check 19 [true,true,false,false,true,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110110100 safe_p10_1100110110101

private theorem safe_p10_110011011011 : check 19 [true,true,false,false,true,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11001101101 : check 19 [true,true,false,false,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110011011010 safe_p10_110011011011

private theorem safe_p10_1100110110 : check 19 [true,true,false,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001101100 safe_p10_11001101101

private theorem safe_p10_1100110111 : check 19 [true,true,false,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011011 : check 19 [true,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110110 safe_p10_1100110111

private theorem safe_p10_11001101 : check 19 [true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110011010 safe_p10_110011011

private theorem safe_p10_1100110 : check 19 [true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11001100 safe_p10_11001101

private theorem safe_p10_1100111 : check 19 [true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110011 : check 19 [true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100110 safe_p10_1100111

private theorem safe_p10_11001 : check 19 [true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110010 safe_p10_110011

private theorem safe_p10_1100 : check 19 [true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11000 safe_p10_11001

private theorem safe_p10_11010000 : check 19 [true,true,false,true,false,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100010 : check 19 [true,true,false,true,false,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100011 : check 19 [true,true,false,true,false,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010001 : check 19 [true,true,false,true,false,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100010 safe_p10_110100011

private theorem safe_p10_1101000 : check 19 [true,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010000 safe_p10_11010001

private theorem safe_p10_1101001000 : check 19 [true,true,false,true,false,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100100100 : check 19 [true,true,false,true,false,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001001010 : check 19 [true,true,false,true,false,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001001011 : check 19 [true,true,false,true,false,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100100101 : check 19 [true,true,false,true,false,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001001010 safe_p10_1101001001011

private theorem safe_p10_11010010010 : check 19 [true,true,false,true,false,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100100100 safe_p10_110100100101

private theorem safe_p10_11010010011 : check 19 [true,true,false,true,false,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001001 : check 19 [true,true,false,true,false,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010010010 safe_p10_11010010011

private theorem safe_p10_110100100 : check 19 [true,true,false,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001000 safe_p10_1101001001

private theorem safe_p10_110100101000 : check 19 [true,true,false,true,false,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001010010 : check 19 [true,true,false,true,false,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001010011 : check 19 [true,true,false,true,false,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100101001 : check 19 [true,true,false,true,false,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001010010 safe_p10_1101001010011

private theorem safe_p10_11010010100 : check 19 [true,true,false,true,false,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100101000 safe_p10_110100101001

private theorem safe_p10_11010010101 : check 19 [true,true,false,true,false,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001010 : check 19 [true,true,false,true,false,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010010100 safe_p10_11010010101

private theorem safe_p10_1101001011 : check 19 [true,true,false,true,false,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100101 : check 19 [true,true,false,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001010 safe_p10_1101001011

private theorem safe_p10_11010010 : check 19 [true,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100100 safe_p10_110100101

private theorem safe_p10_1101001100 : check 19 [true,true,false,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010011010 : check 19 [true,true,false,true,false,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001101100 : check 19 [true,true,false,true,false,false,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101001101101 : check 19 [true,true,false,true,false,false,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110100110110 : check 19 [true,true,false,true,false,false,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001101100 safe_p10_1101001101101

private theorem safe_p10_110100110111 : check 19 [true,true,false,true,false,false,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010011011 : check 19 [true,true,false,true,false,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100110110 safe_p10_110100110111

private theorem safe_p10_1101001101 : check 19 [true,true,false,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010011010 safe_p10_11010011011

private theorem safe_p10_110100110 : check 19 [true,true,false,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101001100 safe_p10_1101001101

private theorem safe_p10_110100111 : check 19 [true,true,false,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010011 : check 19 [true,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100110 safe_p10_110100111

private theorem safe_p10_1101001 : check 19 [true,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010010 safe_p10_11010011

private theorem safe_p10_110100 : check 19 [true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101000 safe_p10_1101001

private theorem safe_p10_11010100000 : check 19 [true,true,false,true,false,true,false,false,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010100001 : check 19 [true,true,false,true,false,true,false,false,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101010000 : check 19 [true,true,false,true,false,true,false,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010100000 safe_p10_11010100001

private theorem safe_p10_1101010001 : check 19 [true,true,false,true,false,true,false,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101000 : check 19 [true,true,false,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010000 safe_p10_1101010001

private theorem safe_p10_1101010010 : check 19 [true,true,false,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101010011 : check 19 [true,true,false,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101001 : check 19 [true,true,false,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010010 safe_p10_1101010011

private theorem safe_p10_11010100 : check 19 [true,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101000 safe_p10_110101001

private theorem safe_p10_1101010100 : check 19 [true,true,false,true,false,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101010 : check 19 [true,true,false,true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101010101100 : check 19 [true,true,false,true,false,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101011010 : check 19 [true,true,false,true,false,true,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101011011 : check 19 [true,true,false,true,false,true,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101010101101 : check 19 [true,true,false,true,false,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010101011010 safe_p10_11010101011011

private theorem safe_p10_110101010110 : check 19 [true,true,false,true,false,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010101100 safe_p10_1101010101101

private theorem safe_p10_110101010111 : check 19 [true,true,false,true,false,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101011 : check 19 [true,true,false,true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101010110 safe_p10_110101010111

private theorem safe_p10_1101010101 : check 19 [true,true,false,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010101010 safe_p10_11010101011

private theorem safe_p10_110101010 : check 19 [true,true,false,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010100 safe_p10_1101010101

private theorem safe_p10_110101011000 : check 19 [true,true,false,true,false,true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101011001 : check 19 [true,true,false,true,false,true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101100 : check 19 [true,true,false,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101011000 safe_p10_110101011001

private theorem safe_p10_1101010110100 : check 19 [true,true,false,true,false,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101010110101 : check 19 [true,true,false,true,false,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101011010 : check 19 [true,true,false,true,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010110100 safe_p10_1101010110101

private theorem safe_p10_110101011011 : check 19 [true,true,false,true,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010101101 : check 19 [true,true,false,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101011010 safe_p10_110101011011

private theorem safe_p10_1101010110 : check 19 [true,true,false,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010101100 safe_p10_11010101101

private theorem safe_p10_1101010111 : check 19 [true,true,false,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101011 : check 19 [true,true,false,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010110 safe_p10_1101010111

private theorem safe_p10_11010101 : check 19 [true,true,false,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101010 safe_p10_110101011

private theorem safe_p10_1101010 : check 19 [true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010100 safe_p10_11010101

private theorem safe_p10_1101011000 : check 19 [true,true,false,true,false,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101100100 : check 19 [true,true,false,true,false,true,true,false,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101100101 : check 19 [true,true,false,true,false,true,true,false,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010110010 : check 19 [true,true,false,true,false,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101100100 safe_p10_110101100101

private theorem safe_p10_1101011001100 : check 19 [true,true,false,true,false,true,true,false,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101011001101 : check 19 [true,true,false,true,false,true,true,false,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101100110 : check 19 [true,true,false,true,false,true,true,false,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101011001100 safe_p10_1101011001101

private theorem safe_p10_110101100111 : check 19 [true,true,false,true,false,true,true,false,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010110011 : check 19 [true,true,false,true,false,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101100110 safe_p10_110101100111

private theorem safe_p10_1101011001 : check 19 [true,true,false,true,false,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010110010 safe_p10_11010110011

private theorem safe_p10_110101100 : check 19 [true,true,false,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101011000 safe_p10_1101011001

private theorem safe_p10_110101101000 : check 19 [true,true,false,true,false,true,true,false,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101011010010 : check 19 [true,true,false,true,false,true,true,false,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101011010011 : check 19 [true,true,false,true,false,true,true,false,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101101001 : check 19 [true,true,false,true,false,true,true,false,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101011010010 safe_p10_1101011010011

private theorem safe_p10_11010110100 : check 19 [true,true,false,true,false,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101101000 safe_p10_110101101001

private theorem safe_p10_110101101010 : check 19 [true,true,false,true,false,true,true,false,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101101011 : check 19 [true,true,false,true,false,true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11010110101 : check 19 [true,true,false,true,false,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101101010 safe_p10_110101101011

private theorem safe_p10_1101011010 : check 19 [true,true,false,true,false,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010110100 safe_p10_11010110101

private theorem safe_p10_1101011011 : check 19 [true,true,false,true,false,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110101101 : check 19 [true,true,false,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101011010 safe_p10_1101011011

private theorem safe_p10_11010110 : check 19 [true,true,false,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110101100 safe_p10_110101101

private theorem safe_p10_11010111 : check 19 [true,true,false,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101011 : check 19 [true,true,false,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010110 safe_p10_11010111

private theorem safe_p10_110101 : check 19 [true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101010 safe_p10_1101011

private theorem safe_p10_11010 : check 19 [true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110100 safe_p10_110101

private theorem safe_p10_110110 : check 19 [true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110111000 : check 19 [true,true,false,true,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110111001 : check 19 [true,true,false,true,true,true,false,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11011100 : check 19 [true,true,false,true,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110111000 safe_p10_110111001

private theorem safe_p10_1101110100 : check 19 [true,true,false,true,true,true,false,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101110101 : check 19 [true,true,false,true,true,true,false,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110111010 : check 19 [true,true,false,true,true,true,false,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101110100 safe_p10_1101110101

private theorem safe_p10_11011101100 : check 19 [true,true,false,true,true,true,false,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11011101101 : check 19 [true,true,false,true,true,true,false,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101110110 : check 19 [true,true,false,true,true,true,false,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11011101100 safe_p10_11011101101

private theorem safe_p10_1101110111 : check 19 [true,true,false,true,true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110111011 : check 19 [true,true,false,true,true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101110110 safe_p10_1101110111

private theorem safe_p10_11011101 : check 19 [true,true,false,true,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110111010 safe_p10_110111011

private theorem safe_p10_1101110 : check 19 [true,true,false,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_11011100 safe_p10_11011101

private theorem safe_p10_1101111000 : check 19 [true,true,false,true,true,true,true,false,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11011110010 : check 19 [true,true,false,true,true,true,true,false,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11011110011 : check 19 [true,true,false,true,true,true,true,false,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101111001 : check 19 [true,true,false,true,true,true,true,false,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11011110010 safe_p10_11011110011

private theorem safe_p10_110111100 : check 19 [true,true,false,true,true,true,true,false,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101111000 safe_p10_1101111001

private theorem safe_p10_1101111010 : check 19 [true,true,false,true,true,true,true,false,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101111011 : check 19 [true,true,false,true,true,true,true,false,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_110111101 : check 19 [true,true,false,true,true,true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101111010 safe_p10_1101111011

private theorem safe_p10_11011110 : check 19 [true,true,false,true,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_110111100 safe_p10_110111101

private theorem safe_p10_11011111 : check 19 [true,true,false,true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1101111 : check 19 [true,true,false,true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11011110 safe_p10_11011111

private theorem safe_p10_110111 : check 19 [true,true,false,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1101110 safe_p10_1101111

private theorem safe_p10_11011 : check 19 [true,true,false,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110110 safe_p10_110111

private theorem safe_p10_1101 : check 19 [true,true,false,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11010 safe_p10_11011

private theorem safe_p10_110 : check 19 [true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_1100 safe_p10_1101

private theorem safe_p10_1110 : check 19 [true,true,true,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_111100 : check 19 [true,true,true,true,false,false] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_111101 : check 19 [true,true,true,true,false,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_11110 : check 19 [true,true,true,true,false] (seed p10) 0 0 true = true :=
  split_check safe_p10_111100 safe_p10_111101

private theorem safe_p10_11111 : check 19 [true,true,true,true,true] (seed p10) 0 0 true = true :=
  by decide +kernel

private theorem safe_p10_1111 : check 19 [true,true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_11110 safe_p10_11111

private theorem safe_p10_111 : check 19 [true,true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_1110 safe_p10_1111

private theorem safe_p10_11 : check 19 [true,true] (seed p10) 0 0 true = true :=
  split_check safe_p10_110 safe_p10_111

private theorem safe_p10_1 : check 19 [true] (seed p10) 0 0 true = true :=
  split_check safe_p10_10 safe_p10_11

theorem safe_p10 : check 19 [] (seed p10) 0 0 true = true :=
  split_check safe_p10_0 safe_p10_1

end LangtonsAnt.FrontClock.Refined
