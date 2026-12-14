import AxialNinePair

/-!
# Parallel masks for the ten-row axial clock

Each bit in a set `S` denotes an entire ten-cell column, encoded by the
index of the bit. Filtering on a cell and toggling that cell in each
surviving column amounts to masking and shifting the 1024-bit set.
-/

namespace LangtonsAnt.AxialTen
open AxialNine (Span)

private def plane : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def testPlane (i : Nat) : Bool :=
  let j := i/1024
  let c := i%1024
  (plane j).testBit c == c.testBit j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem planes : Span testPlane 0 10240 :=
  Span.of_scan (a:=0) (k:=10240) (by decide +kernel)

private theorem plane_eq {c j : Nat} (hc : c<1024) (hj : j<10) :
    (plane j).testBit c = c.testBit j := by
  have h := planes (j*1024+c) (by omega) (by omega)
  unfold testPlane at h
  dsimp only at h
  rw [show (j*1024+c)/1024=j by omega,show (j*1024+c)%1024=c by omega] at h
  exact beq_iff_eq.mp h

private theorem xor_plus {c j : Nat} (h : c.testBit j = false) :
    c ^^^ 2^j = c + 2^j := by
  induction j generalizing c with
  | zero =>
    have h₀ := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
    have h₁ : (c ^^^ 1)%2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have h₂ : (c ^^^ 1)/2=c/2 := by rw [Nat.xor_div_two]; simp
    rw [Nat.pow_zero]
    omega
  | succ j ih =>
    rw [Nat.testBit_succ] at h
    have e := ih h
    have h₁ := Nat.xor_mod_two_eq_one (a:=c) (b:=2^j*2)
    have h₂ : (c ^^^ (2^j*2))/2=c/2+2^j := by
      rw [Nat.xor_div_two, Nat.mul_div_cancel _ (by decide : 0<2)]
      exact e
    rw [Nat.pow_succ]
    omega

private theorem xor_minus {c j : Nat} (h : c.testBit j = true) :
    (c ^^^ 2^j) + 2^j = c := by
  have hi : (c ^^^ 2^j).testBit j = false := by simp [Nat.testBit_xor, h]
  rw [← xor_plus hi, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def pass (S j : Nat) (b : Bool) : Nat :=
  let on := S &&& plane j
  if b then on >>> (1<<<j) else (S ^^^ on) <<< (1<<<j)

theorem pass_mem {S c j : Nat} {b : Bool} (hc : c<1024) (hj : j<10)
    (hv : S.testBit c) (hb : c.testBit j = b) :
    (pass S j b).testBit (c ^^^ 2^j) = true := by
  cases b
  · rw [xor_plus hb]
    simp [pass, Nat.shiftLeft_eq (a:=1), Nat.testBit_shiftLeft, Nat.testBit_and,
      Nat.testBit_xor, hv, plane_eq hc hj, hb]
  · have h := xor_minus hb
    simp only [pass, ↓reduceIte, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul]
    rw [Nat.add_comm, h, Nat.testBit_and, hv, plane_eq hc hj, hb]
    rfl

end LangtonsAnt.AxialTen

