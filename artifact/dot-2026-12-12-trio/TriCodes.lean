import TriData

/-! Exactly 153 potential terminal codes, before the independent high-ink test. -/
namespace LangtonsAnt.ExposedColumn.Trio.Certified
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

private def tally : List Nat → Bool × Nat
  | [] => (true,0)
  | a::xs =>
    let q := tally xs
    (q.1 && !q.2.testBit a, (1 <<< a) ||| q.2)

private theorem in_tally (xs : List Nat) (a : Nat) :
    (tally xs).2.testBit a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [tally]
  | cons b xs ih =>
    change ((1 <<< b) ||| (tally xs).2).testBit a = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    simp [eq_comm]

private theorem clean {xs : List Nat} (h : (tally xs).1=true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_,ih ha⟩
    have hh := (in_tally xs a).mpr hm
    change (!(tally xs).2.testBit a)=true at hb
    simp [hh] at hb

theorem nodup : codes.Nodup := clean (by decide +kernel)
theorem size : codes.length=153 := by decide +kernel
theorem keys : table.permit = (tally codes).2 := by decide +kernel

theorem live_iff (b : Nat) : table.permit.testBit b = true ↔ b ∈ codes := by
  rw [keys,in_tally]

def trimmed := codes.erase 0x18

theorem trimmed_size : trimmed.length=152 := by
  rw [trimmed,List.length_erase_of_mem (by decide +kernel : 0x18 ∈ codes),size]

theorem trimmed_nodup : trimmed.Nodup := nodup.erase _

#print axioms nodup
#print axioms size
#print axioms live_iff
#print axioms trimmed_size
#print axioms trimmed_nodup
end LangtonsAnt.ExposedColumn.Trio.Certified
