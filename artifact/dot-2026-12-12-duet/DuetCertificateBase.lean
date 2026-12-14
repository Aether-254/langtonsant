import DuetAll
import DuetSound

/-!
# Kernel acceptance and finite frontier statistics

The table's live-bit set coincides exactly with the 354 rows verified by
the independent batch proofs. The local episode constraints in this
file deliberately allow the isolated low pair (0x18); a longer fresh
margin excludes it separately.
-/
namespace LangtonsAnt.ExposedColumn.Duet.Certified
open Lift.Grammar

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem test (l : List Nat) (i : Nat) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    change ((1 <<< a) ||| bits l).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    simp [eq_comm]

theorem keys_match : table.live = bits group1 := by decide +kernel

theorem live_iff (b : Nat) : table.live.testBit b = true ↔ b ∈ group1 := by
  rw [keys_match,test]

theorem closed : Closed table := by
  refine ⟨by decide +kernel, ?_⟩
  intro b hb
  exact List.all_eq_true.mp group1_ok b ((live_iff b).mp hb)

theorem size : group1.length = 354 := by decide +kernel

def raw (b : Nat) (f : Nat → Int) (n : Nat) : Int :=
  sum (fun i => if b.testBit i then signed f i else 0) n

def cost (b : Nat) := raw b (fun i => (i:Int)-7) 15

def usage (b h : Nat) : Int :=
  -(raw b (fun _ => 1) h) - raw b (fun _ => 1) (h+1)

def quota : Nat → Nat
  | 4 | 6 => 2
  | 8 => 4
  | 10 => 5
  | 12 => 3
  | 14 => 1
  | _ => 0

def stats (b : Nat) : Bool :=
  decide (cost b ≤ 17) && (cost b != 17 || b == 0x5688) &&
    [0,2,4,6,8,10,12,14].all fun h => decide (usage b h ≤ quota h)

#print axioms closed
end LangtonsAnt.ExposedColumn.Duet.Certified

