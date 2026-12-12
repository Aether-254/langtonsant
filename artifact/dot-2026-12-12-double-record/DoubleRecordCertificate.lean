import DoubleRecordSearch

namespace LangtonsAnt.FrontClock.Double

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem safe_0000 : check 24 24 [false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010000 : check 24 24 [false,false,false,true,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010001 : check 24 24 [false,false,false,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001000 : check 24 24 [false,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_00010000 safe_00010001

private theorem safe_00010010 : check 24 24 [false,false,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010011000 : check 24 24 [false,false,false,true,false,false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000100110010 : check 24 24 [false,false,false,true,false,false,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000100110011 : check 24 24 [false,false,false,true,false,false,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010011001 : check 24 24 [false,false,false,true,false,false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_000100110010 safe_000100110011

private theorem safe_0001001100 : check 24 24 [false,false,false,true,false,false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_00010011000 safe_00010011001

private theorem safe_0001001101 : check 24 24 [false,false,false,true,false,false,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000100110 : check 24 24 [false,false,false,true,false,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0001001100 safe_0001001101

private theorem safe_000100111 : check 24 24 [false,false,false,true,false,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010011 : check 24 24 [false,false,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_000100110 safe_000100111

private theorem safe_0001001 : check 24 24 [false,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_00010010 safe_00010011

private theorem safe_000100 : check 24 24 [false,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0001000 safe_0001001

private theorem safe_000101000 : check 24 24 [false,false,false,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101001000 : check 24 24 [false,false,false,true,false,true,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101001001 : check 24 24 [false,false,false,true,false,true,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010100100 : check 24 24 [false,false,false,true,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_000101001000 safe_000101001001

private theorem safe_000101001010 : check 24 24 [false,false,false,true,false,true,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101001011 : check 24 24 [false,false,false,true,false,true,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00010100101 : check 24 24 [false,false,false,true,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_000101001010 safe_000101001011

private theorem safe_0001010010 : check 24 24 [false,false,false,true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_00010100100 safe_00010100101

private theorem safe_0001010011 : check 24 24 [false,false,false,true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101001 : check 24 24 [false,false,false,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0001010010 safe_0001010011

private theorem safe_00010100 : check 24 24 [false,false,false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_000101000 safe_000101001

private theorem safe_00010101 : check 24 24 [false,false,false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001010 : check 24 24 [false,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_00010100 safe_00010101

private theorem safe_00010110 : check 24 24 [false,false,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101110 : check 24 24 [false,false,false,true,false,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001011110 : check 24 24 [false,false,false,true,false,true,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001011111 : check 24 24 [false,false,false,true,false,true,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000101111 : check 24 24 [false,false,false,true,false,true,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_0001011110 safe_0001011111

private theorem safe_00010111 : check 24 24 [false,false,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_000101110 safe_000101111

private theorem safe_0001011 : check 24 24 [false,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_00010110 safe_00010111

private theorem safe_000101 : check 24 24 [false,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0001010 safe_0001011

private theorem safe_00010 : check 24 24 [false,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_000100 safe_000101

private theorem safe_00011000 : check 24 24 [false,false,false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00011001 : check 24 24 [false,false,false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001100 : check 24 24 [false,false,false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_00011000 safe_00011001

private theorem safe_00011010 : check 24 24 [false,false,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001101100 : check 24 24 [false,false,false,true,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0001101101 : check 24 24 [false,false,false,true,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_000110110 : check 24 24 [false,false,false,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0001101100 safe_0001101101

private theorem safe_000110111 : check 24 24 [false,false,false,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00011011 : check 24 24 [false,false,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_000110110 safe_000110111

private theorem safe_0001101 : check 24 24 [false,false,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_00011010 safe_00011011

private theorem safe_000110 : check 24 24 [false,false,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0001100 safe_0001101

private theorem safe_000111 : check 24 24 [false,false,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00011 : check 24 24 [false,false,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_000110 safe_000111

private theorem safe_0001 : check 24 24 [false,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_00010 safe_00011

private theorem safe_000 : check 24 24 [false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0000 safe_0001

private theorem safe_001 : check 24 24 [false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_00 : check 24 24 [false,false] fresh [] 0 0 true false = true :=
  split_check safe_000 safe_001

private theorem safe_01000 : check 24 24 [false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_010010 : check 24 24 [false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_010011 : check 24 24 [false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01001 : check 24 24 [false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_010010 safe_010011

private theorem safe_0100 : check 24 24 [false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_01000 safe_01001

private theorem safe_0101000 : check 24 24 [false,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_010100100 : check 24 24 [false,true,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_010100101 : check 24 24 [false,true,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01010010 : check 24 24 [false,true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_010100100 safe_010100101

private theorem safe_01010011 : check 24 24 [false,true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0101001 : check 24 24 [false,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01010010 safe_01010011

private theorem safe_010100 : check 24 24 [false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0101000 safe_0101001

private theorem safe_0101010 : check 24 24 [false,true,false,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0101011 : check 24 24 [false,true,false,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_010101 : check 24 24 [false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0101010 safe_0101011

private theorem safe_01010 : check 24 24 [false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_010100 safe_010101

private theorem safe_0101100 : check 24 24 [false,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01011010 : check 24 24 [false,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0101101100 : check 24 24 [false,true,false,true,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01011011010 : check 24 24 [false,true,false,true,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01011011011 : check 24 24 [false,true,false,true,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0101101101 : check 24 24 [false,true,false,true,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01011011010 safe_01011011011

private theorem safe_010110110 : check 24 24 [false,true,false,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0101101100 safe_0101101101

private theorem safe_010110111 : check 24 24 [false,true,false,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01011011 : check 24 24 [false,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_010110110 safe_010110111

private theorem safe_0101101 : check 24 24 [false,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01011010 safe_01011011

private theorem safe_010110 : check 24 24 [false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0101100 safe_0101101

private theorem safe_010111 : check 24 24 [false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01011 : check 24 24 [false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_010110 safe_010111

private theorem safe_0101 : check 24 24 [false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01010 safe_01011

private theorem safe_010 : check 24 24 [false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0100 safe_0101

private theorem safe_01100000 : check 24 24 [false,true,true,false,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01100001 : check 24 24 [false,true,true,false,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0110000 : check 24 24 [false,true,true,false,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_01100000 safe_01100001

private theorem safe_0110001 : check 24 24 [false,true,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011000 : check 24 24 [false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0110000 safe_0110001

private theorem safe_0110010 : check 24 24 [false,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01100110 : check 24 24 [false,true,true,false,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011001110 : check 24 24 [false,true,true,false,false,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011001111 : check 24 24 [false,true,true,false,false,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01100111 : check 24 24 [false,true,true,false,false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_011001110 safe_011001111

private theorem safe_0110011 : check 24 24 [false,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_01100110 safe_01100111

private theorem safe_011001 : check 24 24 [false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0110010 safe_0110011

private theorem safe_01100 : check 24 24 [false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_011000 safe_011001

private theorem safe_01101000 : check 24 24 [false,true,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01101001 : check 24 24 [false,true,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0110100 : check 24 24 [false,true,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_01101000 safe_01101001

private theorem safe_0110101 : check 24 24 [false,true,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011010 : check 24 24 [false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0110100 safe_0110101

private theorem safe_01101100 : check 24 24 [false,true,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0110110100 : check 24 24 [false,true,true,false,true,true,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0110110101 : check 24 24 [false,true,true,false,true,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011011010 : check 24 24 [false,true,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0110110100 safe_0110110101

private theorem safe_011011011 : check 24 24 [false,true,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01101101 : check 24 24 [false,true,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_011011010 safe_011011011

private theorem safe_0110110 : check 24 24 [false,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_01101100 safe_01101101

private theorem safe_0110111 : check 24 24 [false,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011011 : check 24 24 [false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_0110110 safe_0110111

private theorem safe_01101 : check 24 24 [false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_011010 safe_011011

private theorem safe_0110 : check 24 24 [false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_01100 safe_01101

private theorem safe_0111000 : check 24 24 [false,true,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111001 : check 24 24 [false,true,true,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011100 : check 24 24 [false,true,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0111000 safe_0111001

private theorem safe_011101000 : check 24 24 [false,true,true,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111010010 : check 24 24 [false,true,true,true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111010011 : check 24 24 [false,true,true,true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101001 : check 24 24 [false,true,true,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0111010010 safe_0111010011

private theorem safe_01110100 : check 24 24 [false,true,true,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_011101000 safe_011101001

private theorem safe_01110101 : check 24 24 [false,true,true,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111010 : check 24 24 [false,true,true,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_01110100 safe_01110101

private theorem safe_0111011000 : check 24 24 [false,true,true,true,false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011001000 : check 24 24 [false,true,true,true,false,true,true,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011001001 : check 24 24 [false,true,true,true,false,true,true,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101100100 : check 24 24 [false,true,true,true,false,true,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011001000 safe_0111011001001

private theorem safe_011101100101 : check 24 24 [false,true,true,true,false,true,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110010 : check 24 24 [false,true,true,true,false,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_011101100100 safe_011101100101

private theorem safe_0111011001100 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110011010 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011001101100 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110011011010 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110011011011 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011001101101 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110011011010 safe_01110110011011011

private theorem safe_011101100110110 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011001101100 safe_0111011001101101

private theorem safe_011101100110111 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110011011 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_011101100110110 safe_011101100110111

private theorem safe_0111011001101 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110011010 safe_01110110011011

private theorem safe_011101100110 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011001100 safe_0111011001101

private theorem safe_011101100111 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110011 : check 24 24 [false,true,true,true,false,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_011101100110 safe_011101100111

private theorem safe_0111011001 : check 24 24 [false,true,true,true,false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110010 safe_01110110011

private theorem safe_011101100 : check 24 24 [false,true,true,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011000 safe_0111011001

private theorem safe_0111011010000 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010001 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101000 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011010000 safe_0111011010001

private theorem safe_0111011010010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101001 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0111011010010 safe_0111011010011

private theorem safe_01110110100 : check 24 24 [false,true,true,true,false,true,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_011101101000 safe_011101101001

private theorem safe_011101101010000 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101010001 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110101000 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_011101101010000 safe_011101101010001

private theorem safe_01110110101001 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010100 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_01110110101000 safe_01110110101001

private theorem safe_01110110101010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010101100 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110101011010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110101011011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010101101 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110101011010 safe_01110110101011011

private theorem safe_011101101010110 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011010101100 safe_0111011010101101

private theorem safe_011101101010111 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110101011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_011101101010110 safe_011101101010111

private theorem safe_0111011010101 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110101010 safe_01110110101011

private theorem safe_011101101010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011010100 safe_0111011010101

private theorem safe_011101101011000 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010110010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011010110011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101011001 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0111011010110010 safe_0111011010110011

private theorem safe_01110110101100 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_011101101011000 safe_011101101011001

private theorem safe_011101101011010 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101011011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110101101 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_011101101011010 safe_011101101011011

private theorem safe_0111011010110 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_01110110101100 safe_01110110101101

private theorem safe_0111011010111 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101011 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_0111011010110 safe_0111011010111

private theorem safe_01110110101 : check 24 24 [false,true,true,true,false,true,true,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_011101101010 safe_011101101011

private theorem safe_0111011010 : check 24 24 [false,true,true,true,false,true,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_01110110100 safe_01110110101

private theorem safe_01110110110 : check 24 24 [false,true,true,true,false,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011011100 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110111010 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_01110110111011 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011011101 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110111010 safe_01110110111011

private theorem safe_011101101110 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_0111011011100 safe_0111011011101

private theorem safe_0111011011110 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011011111 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_011101101111 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_0111011011110 safe_0111011011111

private theorem safe_01110110111 : check 24 24 [false,true,true,true,false,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_011101101110 safe_011101101111

private theorem safe_0111011011 : check 24 24 [false,true,true,true,false,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110110 safe_01110110111

private theorem safe_011101101 : check 24 24 [false,true,true,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0111011010 safe_0111011011

private theorem safe_01110110 : check 24 24 [false,true,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_011101100 safe_011101101

private theorem safe_01110111 : check 24 24 [false,true,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111011 : check 24 24 [false,true,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_01110110 safe_01110111

private theorem safe_011101 : check 24 24 [false,true,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_0111010 safe_0111011

private theorem safe_01110 : check 24 24 [false,true,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_011100 safe_011101

private theorem safe_01111 : check 24 24 [false,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_0111 : check 24 24 [false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_01110 safe_01111

private theorem safe_011 : check 24 24 [false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_0110 safe_0111

private theorem safe_01 : check 24 24 [false,true] fresh [] 0 0 true false = true :=
  split_check safe_010 safe_011

private theorem safe_0 : check 24 24 [false] fresh [] 0 0 true false = true :=
  split_check safe_00 safe_01

private theorem safe_1000 : check 24 24 [true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001000 : check 24 24 [true,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001001000 : check 24 24 [true,false,false,true,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001001001 : check 24 24 [true,false,false,true,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_100100100 : check 24 24 [true,false,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_1001001000 safe_1001001001

private theorem safe_1001001010 : check 24 24 [true,false,false,true,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010010110 : check 24 24 [true,false,false,true,false,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010010111 : check 24 24 [true,false,false,true,false,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001001011 : check 24 24 [true,false,false,true,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_10010010110 safe_10010010111

private theorem safe_100100101 : check 24 24 [true,false,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1001001010 safe_1001001011

private theorem safe_10010010 : check 24 24 [true,false,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_100100100 safe_100100101

private theorem safe_10010011 : check 24 24 [true,false,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001001 : check 24 24 [true,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_10010010 safe_10010011

private theorem safe_100100 : check 24 24 [true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_1001000 safe_1001001

private theorem safe_100101000 : check 24 24 [true,false,false,true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010100100 : check 24 24 [true,false,false,true,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010100101 : check 24 24 [true,false,false,true,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001010010 : check 24 24 [true,false,false,true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10010100100 safe_10010100101

private theorem safe_1001010011 : check 24 24 [true,false,false,true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_100101001 : check 24 24 [true,false,false,true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1001010010 safe_1001010011

private theorem safe_10010100 : check 24 24 [true,false,false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_100101000 safe_100101001

private theorem safe_10010101 : check 24 24 [true,false,false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001010 : check 24 24 [true,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10010100 safe_10010101

private theorem safe_10010110 : check 24 24 [true,false,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_100101110 : check 24 24 [true,false,false,true,false,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010111100 : check 24 24 [true,false,false,true,false,true,true,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10010111101 : check 24 24 [true,false,false,true,false,true,true,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001011110 : check 24 24 [true,false,false,true,false,true,true,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10010111100 safe_10010111101

private theorem safe_1001011111 : check 24 24 [true,false,false,true,false,true,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_100101111 : check 24 24 [true,false,false,true,false,true,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_1001011110 safe_1001011111

private theorem safe_10010111 : check 24 24 [true,false,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_100101110 safe_100101111

private theorem safe_1001011 : check 24 24 [true,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_10010110 safe_10010111

private theorem safe_100101 : check 24 24 [true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1001010 safe_1001011

private theorem safe_10010 : check 24 24 [true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_100100 safe_100101

private theorem safe_1001100 : check 24 24 [true,false,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1001101 : check 24 24 [true,false,false,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_100110 : check 24 24 [true,false,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_1001100 safe_1001101

private theorem safe_100111 : check 24 24 [true,false,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10011 : check 24 24 [true,false,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_100110 safe_100111

private theorem safe_1001 : check 24 24 [true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_10010 safe_10011

private theorem safe_100 : check 24 24 [true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_1000 safe_1001

private theorem safe_10100000 : check 24 24 [true,false,true,false,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10100001 : check 24 24 [true,false,true,false,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1010000 : check 24 24 [true,false,true,false,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_10100000 safe_10100001

private theorem safe_1010001 : check 24 24 [true,false,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101000 : check 24 24 [true,false,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_1010000 safe_1010001

private theorem safe_101001000 : check 24 24 [true,false,true,false,false,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10100100100 : check 24 24 [true,false,true,false,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1010010010100 : check 24 24 [true,false,true,false,false,true,false,false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1010010010101 : check 24 24 [true,false,true,false,false,true,false,false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101001001010 : check 24 24 [true,false,true,false,false,true,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_1010010010100 safe_1010010010101

private theorem safe_101001001011 : check 24 24 [true,false,true,false,false,true,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10100100101 : check 24 24 [true,false,true,false,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_101001001010 safe_101001001011

private theorem safe_1010010010 : check 24 24 [true,false,true,false,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10100100100 safe_10100100101

private theorem safe_1010010011 : check 24 24 [true,false,true,false,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101001001 : check 24 24 [true,false,true,false,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1010010010 safe_1010010011

private theorem safe_10100100 : check 24 24 [true,false,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_101001000 safe_101001001

private theorem safe_101001010 : check 24 24 [true,false,true,false,false,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101001011 : check 24 24 [true,false,true,false,false,true,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10100101 : check 24 24 [true,false,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_101001010 safe_101001011

private theorem safe_1010010 : check 24 24 [true,false,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10100100 safe_10100101

private theorem safe_1010011 : check 24 24 [true,false,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101001 : check 24 24 [true,false,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1010010 safe_1010011

private theorem safe_10100 : check 24 24 [true,false,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_101000 safe_101001

private theorem safe_1010100 : check 24 24 [true,false,true,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1010101 : check 24 24 [true,false,true,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101010 : check 24 24 [true,false,true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_1010100 safe_1010101

private theorem safe_10101100 : check 24 24 [true,false,true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10101101 : check 24 24 [true,false,true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1010110 : check 24 24 [true,false,true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10101100 safe_10101101

private theorem safe_1010111 : check 24 24 [true,false,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101011 : check 24 24 [true,false,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_1010110 safe_1010111

private theorem safe_10101 : check 24 24 [true,false,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_101010 safe_101011

private theorem safe_1010 : check 24 24 [true,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10100 safe_10101

private theorem safe_1011000 : check 24 24 [true,false,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10110010 : check 24 24 [true,false,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10110011 : check 24 24 [true,false,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1011001 : check 24 24 [true,false,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_10110010 safe_10110011

private theorem safe_101100 : check 24 24 [true,false,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_1011000 safe_1011001

private theorem safe_101101 : check 24 24 [true,false,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10110 : check 24 24 [true,false,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_101100 safe_101101

private theorem safe_101110 : check 24 24 [true,false,true,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101111000 : check 24 24 [true,false,true,true,true,true,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10111100100 : check 24 24 [true,false,true,true,true,true,false,false,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_10111100101 : check 24 24 [true,false,true,true,true,true,false,false,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1011110010 : check 24 24 [true,false,true,true,true,true,false,false,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10111100100 safe_10111100101

private theorem safe_1011110011 : check 24 24 [true,false,true,true,true,true,false,false,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101111001 : check 24 24 [true,false,true,true,true,true,false,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1011110010 safe_1011110011

private theorem safe_10111100 : check 24 24 [true,false,true,true,true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_101111000 safe_101111001

private theorem safe_10111101 : check 24 24 [true,false,true,true,true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1011110 : check 24 24 [true,false,true,true,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_10111100 safe_10111101

private theorem safe_1011111 : check 24 24 [true,false,true,true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_101111 : check 24 24 [true,false,true,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_1011110 safe_1011111

private theorem safe_10111 : check 24 24 [true,false,true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_101110 safe_101111

private theorem safe_1011 : check 24 24 [true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_10110 safe_10111

private theorem safe_101 : check 24 24 [true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_1010 safe_1011

private theorem safe_10 : check 24 24 [true,false] fresh [] 0 0 true false = true :=
  split_check safe_100 safe_101

private theorem safe_110000 : check 24 24 [true,true,false,false,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_110001 : check 24 24 [true,true,false,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_11000 : check 24 24 [true,true,false,false,false] fresh [] 0 0 true false = true :=
  split_check safe_110000 safe_110001

private theorem safe_11001 : check 24 24 [true,true,false,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1100 : check 24 24 [true,true,false,false] fresh [] 0 0 true false = true :=
  split_check safe_11000 safe_11001

private theorem safe_1101 : check 24 24 [true,true,false,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_110 : check 24 24 [true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_1100 safe_1101

private theorem safe_11100 : check 24 24 [true,true,true,false,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_111010 : check 24 24 [true,true,true,false,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1110110 : check 24 24 [true,true,true,false,true,true,false] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_1110111 : check 24 24 [true,true,true,false,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_111011 : check 24 24 [true,true,true,false,true,true] fresh [] 0 0 true false = true :=
  split_check safe_1110110 safe_1110111

private theorem safe_11101 : check 24 24 [true,true,true,false,true] fresh [] 0 0 true false = true :=
  split_check safe_111010 safe_111011

private theorem safe_1110 : check 24 24 [true,true,true,false] fresh [] 0 0 true false = true :=
  split_check safe_11100 safe_11101

private theorem safe_1111 : check 24 24 [true,true,true,true] fresh [] 0 0 true false = true :=
  by decide +kernel

private theorem safe_111 : check 24 24 [true,true,true] fresh [] 0 0 true false = true :=
  split_check safe_1110 safe_1111

private theorem safe_11 : check 24 24 [true,true] fresh [] 0 0 true false = true :=
  split_check safe_110 safe_111

private theorem safe_1 : check 24 24 [true] fresh [] 0 0 true false = true :=
  split_check safe_10 safe_11

theorem safe : check 24 24 [] fresh [] 0 0 true false = true :=
  split_check safe_0 safe_1

end LangtonsAnt.FrontClock.Double
