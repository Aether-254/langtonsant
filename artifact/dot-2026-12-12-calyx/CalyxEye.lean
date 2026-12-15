import CalyxMass

/-!
# A 29-state local observer

The subscript on q records the changes of bit (0=same, 1=change)
in a currently remembered suffix. Its final bit b fixes all the
other letters of that suffix. A missing transition always completes
a first-return contradiction four or eight turns later.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 3000000
inductive Stem where
  | q
  | q0
  | q1
  | q00
  | q01
  | q10
  | q11
  | q000
  | q001
  | q010
  | q100
  | q101
  | q110
  | q0010
  | q0100
  | q1010
  | q1100
  | q00100
  | q01000
  | q10100
  | q11000
  | q001000
  | q010001
  | q101000
  | q110001
  | q0010001
  | q0100010
  | q1010001
  | q1100010

def Stem.stamp : Stem → Bool → List Bool
  | .q, b => [b]
  | .q0, b => [b,b]
  | .q1, b => [!b,b]
  | .q00, b => [b,b,b]
  | .q01, b => [!b,!b,b]
  | .q10, b => [!b,b,b]
  | .q11, b => [b,!b,b]
  | .q000, b => [b,b,b,b]
  | .q001, b => [!b,!b,!b,b]
  | .q010, b => [!b,!b,b,b]
  | .q100, b => [!b,b,b,b]
  | .q101, b => [b,!b,!b,b]
  | .q110, b => [b,!b,b,b]
  | .q0010, b => [!b,!b,!b,b,b]
  | .q0100, b => [!b,!b,b,b,b]
  | .q1010, b => [b,!b,!b,b,b]
  | .q1100, b => [b,!b,b,b,b]
  | .q00100, b => [!b,!b,!b,b,b,b]
  | .q01000, b => [!b,!b,b,b,b,b]
  | .q10100, b => [b,!b,!b,b,b,b]
  | .q11000, b => [b,!b,b,b,b,b]
  | .q001000, b => [!b,!b,!b,b,b,b,b]
  | .q010001, b => [b,b,!b,!b,!b,!b,b]
  | .q101000, b => [b,!b,!b,b,b,b,b]
  | .q110001, b => [!b,b,!b,!b,!b,!b,b]
  | .q0010001, b => [b,b,b,!b,!b,!b,!b,b]
  | .q0100010, b => [b,b,!b,!b,!b,!b,b,b]
  | .q1010001, b => [!b,b,b,!b,!b,!b,!b,b]
  | .q1100010, b => [!b,b,!b,!b,!b,!b,b,b]

def Stem.go : Stem → Bool → Option Stem
  | .q, b => if b then some .q1 else some .q0
  | .q0, b => if b then some .q01 else some .q00
  | .q1, b => if b then some .q11 else some .q10
  | .q00, b => if b then some .q001 else some .q000
  | .q01, b => if b then some .q11 else some .q010
  | .q10, b => if b then some .q101 else some .q100
  | .q11, b => if b then some .q11 else some .q110
  | .q000, b => if b then some .q001 else none
  | .q001, b => if b then some .q11 else some .q0010
  | .q010, b => if b then some .q101 else some .q0100
  | .q100, b => if b then none else some .q000
  | .q101, b => if b then some .q11 else some .q1010
  | .q110, b => if b then some .q101 else some .q1100
  | .q0010, b => if b then some .q101 else some .q00100
  | .q0100, b => if b then none else some .q01000
  | .q1010, b => if b then some .q101 else some .q10100
  | .q1100, b => if b then none else some .q11000
  | .q00100, b => if b then none else some .q001000
  | .q01000, b => if b then some .q010001 else none
  | .q10100, b => if b then none else some .q101000
  | .q11000, b => if b then some .q110001 else none
  | .q001000, b => if b then some .q0010001 else none
  | .q010001, b => if b then some .q11 else some .q0100010
  | .q101000, b => if b then some .q1010001 else none
  | .q110001, b => if b then some .q11 else some .q1100010
  | .q0010001, b => if b then some .q11 else none
  | .q0100010, b => if b then some .q101 else none
  | .q1010001, b => if b then none else some .q0100010
  | .q1100010, b => if b then none else some .q00100

def Stem.price : Stem → Nat
  | .q => 10000
  | .q0 => 8933
  | .q1 => 8063
  | .q00 => 7185
  | .q01 => 7997
  | .q10 => 5950
  | .q11 => 7754
  | .q000 => 4524
  | .q001 => 7688
  | .q010 => 5838
  | .q100 => 2662
  | .q101 => 7451
  | .q110 => 5424
  | .q0010 => 5313
  | .q0100 => 2472
  | .q1010 => 4909
  | .q1100 => 1769
  | .q00100 => 1579
  | .q01000 => 4202
  | .q10100 => 893
  | .q11000 => 3006
  | .q001000 => 2684
  | .q010001 => 7141
  | .q101000 => 1518
  | .q110001 => 5109
  | .q0010001 => 4562
  | .q0100010 => 4384
  | .q1010001 => 2579
  | .q1100010 => 929

def eye : Net Stem := ⟨.q,Stem.stamp,Stem.go,Stem.price⟩

theorem begins (c : Bool) : eye.stamp eye.start c=[c] := rfl

theorem fee (i : Stem) : 893≤eye.price i := by
  cases i <;> decide

theorem afford (i : Stem) : eye.Affords 17 10 i := by
  unfold Net.Affords
  cases i <;> decide

theorem checked (i : Stem) (c b : Bool) : eye.check i c b=true := by
  cases i <;> cases c <;> cases b <;> rfl

theorem safe (n : Nat) : 10^n*(eye.full n).length≤14*17^n :=
  eye.estimate (by decide : 0<893) fee afford (by decide) (by decide) n

#print axioms begins
#print axioms fee
#print axioms afford
#print axioms checked
#print axioms safe
end LangtonsAnt.Pigment.Calyx
