import FrontClockSearch

namespace LangtonsAnt.FrontClock

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem safe_fresh : check 8 [] fresh 0 0 true = true :=
  by decide +kernel

theorem safe_five : check 13 [] five 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_0000 : check 16 [false,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_000100 : check 16 [false,false,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_000101 : check 16 [false,false,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_00010 : check 16 [false,false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_000100 safe_eight_000101

private theorem safe_eight_00011 : check 16 [false,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_0001 : check 16 [false,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_00010 safe_eight_00011

private theorem safe_eight_000 : check 16 [false,false,false] eight 0 0 true = true :=
  split_check safe_eight_0000 safe_eight_0001

private theorem safe_eight_00100 : check 16 [false,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_001010 : check 16 [false,false,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_001011 : check 16 [false,false,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_00101 : check 16 [false,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_001010 safe_eight_001011

private theorem safe_eight_0010 : check 16 [false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_00100 safe_eight_00101

private theorem safe_eight_001100 : check 16 [false,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_001101 : check 16 [false,false,true,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_00110 : check 16 [false,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_001100 safe_eight_001101

private theorem safe_eight_00111 : check 16 [false,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_0011 : check 16 [false,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_00110 safe_eight_00111

private theorem safe_eight_001 : check 16 [false,false,true] eight 0 0 true = true :=
  split_check safe_eight_0010 safe_eight_0011

private theorem safe_eight_00 : check 16 [false,false] eight 0 0 true = true :=
  split_check safe_eight_000 safe_eight_001

private theorem safe_eight_01 : check 16 [false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_0 : check 16 [false] eight 0 0 true = true :=
  split_check safe_eight_00 safe_eight_01

private theorem safe_eight_100000 : check 16 [true,false,false,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1000010 : check 16 [true,false,false,false,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1000011 : check 16 [true,false,false,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100001 : check 16 [true,false,false,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_1000010 safe_eight_1000011

private theorem safe_eight_10000 : check 16 [true,false,false,false,false] eight 0 0 true = true :=
  split_check safe_eight_100000 safe_eight_100001

private theorem safe_eight_10001 : check 16 [true,false,false,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1000 : check 16 [true,false,false,false] eight 0 0 true = true :=
  split_check safe_eight_10000 safe_eight_10001

private theorem safe_eight_100100 : check 16 [true,false,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1001010 : check 16 [true,false,false,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100101100 : check 16 [true,false,false,true,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100101101 : check 16 [true,false,false,true,false,true,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10010110 : check 16 [true,false,false,true,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_100101100 safe_eight_100101101

private theorem safe_eight_10010111 : check 16 [true,false,false,true,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1001011 : check 16 [true,false,false,true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_10010110 safe_eight_10010111

private theorem safe_eight_100101 : check 16 [true,false,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_1001010 safe_eight_1001011

private theorem safe_eight_10010 : check 16 [true,false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_100100 safe_eight_100101

private theorem safe_eight_10011000 : check 16 [true,false,false,true,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100110010 : check 16 [true,false,false,true,true,false,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100110011 : check 16 [true,false,false,true,true,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10011001 : check 16 [true,false,false,true,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_100110010 safe_eight_100110011

private theorem safe_eight_1001100 : check 16 [true,false,false,true,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_10011000 safe_eight_10011001

private theorem safe_eight_100110100 : check 16 [true,false,false,true,true,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_100110101 : check 16 [true,false,false,true,true,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10011010 : check 16 [true,false,false,true,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_100110100 safe_eight_100110101

private theorem safe_eight_10011011 : check 16 [true,false,false,true,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1001101 : check 16 [true,false,false,true,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_10011010 safe_eight_10011011

private theorem safe_eight_100110 : check 16 [true,false,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_1001100 safe_eight_1001101

private theorem safe_eight_100111 : check 16 [true,false,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10011 : check 16 [true,false,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_100110 safe_eight_100111

private theorem safe_eight_1001 : check 16 [true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_10010 safe_eight_10011

private theorem safe_eight_100 : check 16 [true,false,false] eight 0 0 true = true :=
  split_check safe_eight_1000 safe_eight_1001

private theorem safe_eight_101000 : check 16 [true,false,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10100100 : check 16 [true,false,true,false,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101001010 : check 16 [true,false,true,false,false,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101001011 : check 16 [true,false,true,false,false,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10100101 : check 16 [true,false,true,false,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_101001010 safe_eight_101001011

private theorem safe_eight_1010010 : check 16 [true,false,true,false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_10100100 safe_eight_10100101

private theorem safe_eight_101001100 : check 16 [true,false,true,false,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101001101 : check 16 [true,false,true,false,false,true,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10100110 : check 16 [true,false,true,false,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_101001100 safe_eight_101001101

private theorem safe_eight_10100111 : check 16 [true,false,true,false,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1010011 : check 16 [true,false,true,false,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_10100110 safe_eight_10100111

private theorem safe_eight_101001 : check 16 [true,false,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_1010010 safe_eight_1010011

private theorem safe_eight_10100 : check 16 [true,false,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_101000 safe_eight_101001

private theorem safe_eight_10101000 : check 16 [true,false,true,false,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1010100100 : check 16 [true,false,true,false,true,false,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1010100101 : check 16 [true,false,true,false,true,false,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101010010 : check 16 [true,false,true,false,true,false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_1010100100 safe_eight_1010100101

private theorem safe_eight_101010011 : check 16 [true,false,true,false,true,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10101001 : check 16 [true,false,true,false,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_101010010 safe_eight_101010011

private theorem safe_eight_1010100 : check 16 [true,false,true,false,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_10101000 safe_eight_10101001

private theorem safe_eight_101010100 : check 16 [true,false,true,false,true,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101010101 : check 16 [true,false,true,false,true,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10101010 : check 16 [true,false,true,false,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_101010100 safe_eight_101010101

private theorem safe_eight_10101011 : check 16 [true,false,true,false,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1010101 : check 16 [true,false,true,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_10101010 safe_eight_10101011

private theorem safe_eight_101010 : check 16 [true,false,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_1010100 safe_eight_1010101

private theorem safe_eight_1010110 : check 16 [true,false,true,false,true,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1010111 : check 16 [true,false,true,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101011 : check 16 [true,false,true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_1010110 safe_eight_1010111

private theorem safe_eight_10101 : check 16 [true,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_101010 safe_eight_101011

private theorem safe_eight_1010 : check 16 [true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_10100 safe_eight_10101

private theorem safe_eight_1011000 : check 16 [true,false,true,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10110010 : check 16 [true,false,true,true,false,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10110011 : check 16 [true,false,true,true,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1011001 : check 16 [true,false,true,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_10110010 safe_eight_10110011

private theorem safe_eight_101100 : check 16 [true,false,true,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_1011000 safe_eight_1011001

private theorem safe_eight_10110100 : check 16 [true,false,true,true,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10110101 : check 16 [true,false,true,true,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1011010 : check 16 [true,false,true,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_10110100 safe_eight_10110101

private theorem safe_eight_101101100 : check 16 [true,false,true,true,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101101101 : check 16 [true,false,true,true,false,true,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_10110110 : check 16 [true,false,true,true,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_101101100 safe_eight_101101101

private theorem safe_eight_10110111 : check 16 [true,false,true,true,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1011011 : check 16 [true,false,true,true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_10110110 safe_eight_10110111

private theorem safe_eight_101101 : check 16 [true,false,true,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_1011010 safe_eight_1011011

private theorem safe_eight_10110 : check 16 [true,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_101100 safe_eight_101101

private theorem safe_eight_101110 : check 16 [true,false,true,true,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1011110 : check 16 [true,false,true,true,true,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1011111 : check 16 [true,false,true,true,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_101111 : check 16 [true,false,true,true,true,true] eight 0 0 true = true :=
  split_check safe_eight_1011110 safe_eight_1011111

private theorem safe_eight_10111 : check 16 [true,false,true,true,true] eight 0 0 true = true :=
  split_check safe_eight_101110 safe_eight_101111

private theorem safe_eight_1011 : check 16 [true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_10110 safe_eight_10111

private theorem safe_eight_101 : check 16 [true,false,true] eight 0 0 true = true :=
  split_check safe_eight_1010 safe_eight_1011

private theorem safe_eight_10 : check 16 [true,false] eight 0 0 true = true :=
  split_check safe_eight_100 safe_eight_101

private theorem safe_eight_11000 : check 16 [true,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11001000 : check 16 [true,true,false,false,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110010010 : check 16 [true,true,false,false,true,false,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110010011 : check 16 [true,true,false,false,true,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11001001 : check 16 [true,true,false,false,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_110010010 safe_eight_110010011

private theorem safe_eight_1100100 : check 16 [true,true,false,false,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_11001000 safe_eight_11001001

private theorem safe_eight_11001010 : check 16 [true,true,false,false,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11001011 : check 16 [true,true,false,false,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1100101 : check 16 [true,true,false,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_11001010 safe_eight_11001011

private theorem safe_eight_110010 : check 16 [true,true,false,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_1100100 safe_eight_1100101

private theorem safe_eight_11001100 : check 16 [true,true,false,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11001101 : check 16 [true,true,false,false,true,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1100110 : check 16 [true,true,false,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_11001100 safe_eight_11001101

private theorem safe_eight_1100111 : check 16 [true,true,false,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110011 : check 16 [true,true,false,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_1100110 safe_eight_1100111

private theorem safe_eight_11001 : check 16 [true,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_110010 safe_eight_110011

private theorem safe_eight_1100 : check 16 [true,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_11000 safe_eight_11001

private theorem safe_eight_1101000 : check 16 [true,true,false,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1101001 : check 16 [true,true,false,true,false,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110100 : check 16 [true,true,false,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_1101000 safe_eight_1101001

private theorem safe_eight_11010100 : check 16 [true,true,false,true,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110101010 : check 16 [true,true,false,true,false,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110101011 : check 16 [true,true,false,true,false,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11010101 : check 16 [true,true,false,true,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_110101010 safe_eight_110101011

private theorem safe_eight_1101010 : check 16 [true,true,false,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_11010100 safe_eight_11010101

private theorem safe_eight_110101100 : check 16 [true,true,false,true,false,true,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1101011010 : check 16 [true,true,false,true,false,true,true,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1101011011 : check 16 [true,true,false,true,false,true,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110101101 : check 16 [true,true,false,true,false,true,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_1101011010 safe_eight_1101011011

private theorem safe_eight_11010110 : check 16 [true,true,false,true,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_110101100 safe_eight_110101101

private theorem safe_eight_11010111 : check 16 [true,true,false,true,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1101011 : check 16 [true,true,false,true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_11010110 safe_eight_11010111

private theorem safe_eight_110101 : check 16 [true,true,false,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_1101010 safe_eight_1101011

private theorem safe_eight_11010 : check 16 [true,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_110100 safe_eight_110101

private theorem safe_eight_11011000 : check 16 [true,true,false,true,true,false,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110110010 : check 16 [true,true,false,true,true,false,false,true,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110110011 : check 16 [true,true,false,true,true,false,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11011001 : check 16 [true,true,false,true,true,false,false,true] eight 0 0 true = true :=
  split_check safe_eight_110110010 safe_eight_110110011

private theorem safe_eight_1101100 : check 16 [true,true,false,true,true,false,false] eight 0 0 true = true :=
  split_check safe_eight_11011000 safe_eight_11011001

private theorem safe_eight_110110100 : check 16 [true,true,false,true,true,false,true,false,false] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_110110101 : check 16 [true,true,false,true,true,false,true,false,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11011010 : check 16 [true,true,false,true,true,false,true,false] eight 0 0 true = true :=
  split_check safe_eight_110110100 safe_eight_110110101

private theorem safe_eight_11011011 : check 16 [true,true,false,true,true,false,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_1101101 : check 16 [true,true,false,true,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_11011010 safe_eight_11011011

private theorem safe_eight_110110 : check 16 [true,true,false,true,true,false] eight 0 0 true = true :=
  split_check safe_eight_1101100 safe_eight_1101101

private theorem safe_eight_110111 : check 16 [true,true,false,true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11011 : check 16 [true,true,false,true,true] eight 0 0 true = true :=
  split_check safe_eight_110110 safe_eight_110111

private theorem safe_eight_1101 : check 16 [true,true,false,true] eight 0 0 true = true :=
  split_check safe_eight_11010 safe_eight_11011

private theorem safe_eight_110 : check 16 [true,true,false] eight 0 0 true = true :=
  split_check safe_eight_1100 safe_eight_1101

private theorem safe_eight_111 : check 16 [true,true,true] eight 0 0 true = true :=
  by decide +kernel

private theorem safe_eight_11 : check 16 [true,true] eight 0 0 true = true :=
  split_check safe_eight_110 safe_eight_111

private theorem safe_eight_1 : check 16 [true] eight 0 0 true = true :=
  split_check safe_eight_10 safe_eight_11

theorem safe_eight : check 16 [] eight 0 0 true = true :=
  split_check safe_eight_0 safe_eight_1

end LangtonsAnt.FrontClock
