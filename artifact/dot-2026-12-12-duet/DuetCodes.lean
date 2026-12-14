import DuetCertificate

/-! Duplicate-free indexing of the checked frontier rows. -/
namespace LangtonsAnt.ExposedColumn.Duet.Certified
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

theorem nodup : group1.Nodup := clean (by decide +kernel)

def codes := group1.erase 0x18

theorem codes_size : codes.length=353 := by
  rw [codes,List.length_erase_of_mem (by decide +kernel : 0x18 ∈ group1),size]

theorem codes_nodup : codes.Nodup := nodup.erase _

#print axioms nodup
#print axioms codes_size
#print axioms codes_nodup
end LangtonsAnt.ExposedColumn.Duet.Certified
