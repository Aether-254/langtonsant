import TwelveEnergyCheck

/-!
# Checking class-specific launch vectors

The machine words in the executable checker are not trusted.  Cases use
the actual legal masks of the western episode tables.  The unrestricted
class uses the original gate vector directly.
-/
namespace LangtonsAnt.Twelve.Energy

private def Slice (k : Kind) (h i : Nat) : Prop :=
  ∀ s : Fin 32, ∀ a : Fin 32,
    (words k h).testBit (32*(32*i+s.val)+a.val) =
      (k.table.legal h).testBit (bump (32*i+s.val) a.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem low_2_0 : Slice .low 2 0 := by unfold Slice; decide +kernel
private theorem low_2_1 : Slice .low 2 1 := by unfold Slice; decide +kernel
private theorem low_2_2 : Slice .low 2 2 := by unfold Slice; decide +kernel
private theorem low_2_3 : Slice .low 2 3 := by unfold Slice; decide +kernel
private theorem low_2_4 : Slice .low 2 4 := by unfold Slice; decide +kernel
private theorem low_2_5 : Slice .low 2 5 := by unfold Slice; decide +kernel
private theorem low_2_6 : Slice .low 2 6 := by unfold Slice; decide +kernel
private theorem low_2_7 : Slice .low 2 7 := by unfold Slice; decide +kernel
private theorem low_4_0 : Slice .low 4 0 := by unfold Slice; decide +kernel
private theorem low_4_1 : Slice .low 4 1 := by unfold Slice; decide +kernel
private theorem low_4_2 : Slice .low 4 2 := by unfold Slice; decide +kernel
private theorem low_4_3 : Slice .low 4 3 := by unfold Slice; decide +kernel
private theorem low_4_4 : Slice .low 4 4 := by unfold Slice; decide +kernel
private theorem low_4_5 : Slice .low 4 5 := by unfold Slice; decide +kernel
private theorem low_4_6 : Slice .low 4 6 := by unfold Slice; decide +kernel
private theorem low_4_7 : Slice .low 4 7 := by unfold Slice; decide +kernel
private theorem low_6_0 : Slice .low 6 0 := by unfold Slice; decide +kernel
private theorem low_6_1 : Slice .low 6 1 := by unfold Slice; decide +kernel
private theorem low_6_2 : Slice .low 6 2 := by unfold Slice; decide +kernel
private theorem low_6_3 : Slice .low 6 3 := by unfold Slice; decide +kernel
private theorem low_6_4 : Slice .low 6 4 := by unfold Slice; decide +kernel
private theorem low_6_5 : Slice .low 6 5 := by unfold Slice; decide +kernel
private theorem low_6_6 : Slice .low 6 6 := by unfold Slice; decide +kernel
private theorem low_6_7 : Slice .low 6 7 := by unfold Slice; decide +kernel
private theorem mid_2_0 : Slice .mid 2 0 := by unfold Slice; decide +kernel
private theorem mid_2_1 : Slice .mid 2 1 := by unfold Slice; decide +kernel
private theorem mid_2_2 : Slice .mid 2 2 := by unfold Slice; decide +kernel
private theorem mid_2_3 : Slice .mid 2 3 := by unfold Slice; decide +kernel
private theorem mid_2_4 : Slice .mid 2 4 := by unfold Slice; decide +kernel
private theorem mid_2_5 : Slice .mid 2 5 := by unfold Slice; decide +kernel
private theorem mid_2_6 : Slice .mid 2 6 := by unfold Slice; decide +kernel
private theorem mid_2_7 : Slice .mid 2 7 := by unfold Slice; decide +kernel
private theorem mid_4_0 : Slice .mid 4 0 := by unfold Slice; decide +kernel
private theorem mid_4_1 : Slice .mid 4 1 := by unfold Slice; decide +kernel
private theorem mid_4_2 : Slice .mid 4 2 := by unfold Slice; decide +kernel
private theorem mid_4_3 : Slice .mid 4 3 := by unfold Slice; decide +kernel
private theorem mid_4_4 : Slice .mid 4 4 := by unfold Slice; decide +kernel
private theorem mid_4_5 : Slice .mid 4 5 := by unfold Slice; decide +kernel
private theorem mid_4_6 : Slice .mid 4 6 := by unfold Slice; decide +kernel
private theorem mid_4_7 : Slice .mid 4 7 := by unfold Slice; decide +kernel
private theorem mid_6_0 : Slice .mid 6 0 := by unfold Slice; decide +kernel
private theorem mid_6_1 : Slice .mid 6 1 := by unfold Slice; decide +kernel
private theorem mid_6_2 : Slice .mid 6 2 := by unfold Slice; decide +kernel
private theorem mid_6_3 : Slice .mid 6 3 := by unfold Slice; decide +kernel
private theorem mid_6_4 : Slice .mid 6 4 := by unfold Slice; decide +kernel
private theorem mid_6_5 : Slice .mid 6 5 := by unfold Slice; decide +kernel
private theorem mid_6_6 : Slice .mid 6 6 := by unfold Slice; decide +kernel
private theorem mid_6_7 : Slice .mid 6 7 := by unfold Slice; decide +kernel
private theorem top_2_0 : Slice .top 2 0 := by unfold Slice; decide +kernel
private theorem top_2_1 : Slice .top 2 1 := by unfold Slice; decide +kernel
private theorem top_2_2 : Slice .top 2 2 := by unfold Slice; decide +kernel
private theorem top_2_3 : Slice .top 2 3 := by unfold Slice; decide +kernel
private theorem top_2_4 : Slice .top 2 4 := by unfold Slice; decide +kernel
private theorem top_2_5 : Slice .top 2 5 := by unfold Slice; decide +kernel
private theorem top_2_6 : Slice .top 2 6 := by unfold Slice; decide +kernel
private theorem top_2_7 : Slice .top 2 7 := by unfold Slice; decide +kernel
private theorem top_4_0 : Slice .top 4 0 := by unfold Slice; decide +kernel
private theorem top_4_1 : Slice .top 4 1 := by unfold Slice; decide +kernel
private theorem top_4_2 : Slice .top 4 2 := by unfold Slice; decide +kernel
private theorem top_4_3 : Slice .top 4 3 := by unfold Slice; decide +kernel
private theorem top_4_4 : Slice .top 4 4 := by unfold Slice; decide +kernel
private theorem top_4_5 : Slice .top 4 5 := by unfold Slice; decide +kernel
private theorem top_4_6 : Slice .top 4 6 := by unfold Slice; decide +kernel
private theorem top_4_7 : Slice .top 4 7 := by unfold Slice; decide +kernel
private theorem top_6_0 : Slice .top 6 0 := by unfold Slice; decide +kernel
private theorem top_6_1 : Slice .top 6 1 := by unfold Slice; decide +kernel
private theorem top_6_2 : Slice .top 6 2 := by unfold Slice; decide +kernel
private theorem top_6_3 : Slice .top 6 3 := by unfold Slice; decide +kernel
private theorem top_6_4 : Slice .top 6 4 := by unfold Slice; decide +kernel
private theorem top_6_5 : Slice .top 6 5 := by unfold Slice; decide +kernel
private theorem top_6_6 : Slice .top 6 6 := by unfold Slice; decide +kernel
private theorem top_6_7 : Slice .top 6 7 := by unfold Slice; decide +kernel

private theorem slices (k : Kind) (h i : Nat) (hi : i < 8) : Slice k h i := by
  have pick (c : Kind) (g : Nat) (a : Slice c g 0) (b : Slice c g 1) (d : Slice c g 2)
      (e : Slice c g 3) (f : Slice c g 4) (p : Slice c g 5) (q : Slice c g 6)
      (r : Slice c g 7) : Slice c g i := by
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have p2 : Slice k 2 i := by
    cases k
    · exact pick .low 2 low_2_0 low_2_1 low_2_2 low_2_3 low_2_4 low_2_5 low_2_6 low_2_7
    · exact pick .mid 2 mid_2_0 mid_2_1 mid_2_2 mid_2_3 mid_2_4 mid_2_5 mid_2_6 mid_2_7
    · exact pick .top 2 top_2_0 top_2_1 top_2_2 top_2_3 top_2_4 top_2_5 top_2_6 top_2_7
    · exact pick .top 2 top_2_0 top_2_1 top_2_2 top_2_3 top_2_4 top_2_5 top_2_6 top_2_7
  have p4 : Slice k 4 i := by
    cases k
    · exact pick .low 4 low_4_0 low_4_1 low_4_2 low_4_3 low_4_4 low_4_5 low_4_6 low_4_7
    · exact pick .mid 4 mid_4_0 mid_4_1 mid_4_2 mid_4_3 mid_4_4 mid_4_5 mid_4_6 mid_4_7
    · exact pick .top 4 top_4_0 top_4_1 top_4_2 top_4_3 top_4_4 top_4_5 top_4_6 top_4_7
    · exact pick .top 4 top_4_0 top_4_1 top_4_2 top_4_3 top_4_4 top_4_5 top_4_6 top_4_7
  have p6 : Slice k 6 i := by
    cases k
    · exact pick .low 6 low_6_0 low_6_1 low_6_2 low_6_3 low_6_4 low_6_5 low_6_6 low_6_7
    · exact pick .mid 6 mid_6_0 mid_6_1 mid_6_2 mid_6_3 mid_6_4 mid_6_5 mid_6_6 mid_6_7
    · exact pick .top 6 top_6_0 top_6_1 top_6_2 top_6_3 top_6_4 top_6_5 top_6_6 top_6_7
    · exact pick .top 6 top_6_0 top_6_1 top_6_2 top_6_3 top_6_4 top_6_5 top_6_6 top_6_7
  by_cases h2 : h=2
  · subst h; exact p2
  by_cases h4 : h=4
  · subst h; exact p4
  intro s a
  rw [show words k h = words k 6 by cases k <;> simp [words,h2,h4],
    show k.table.legal h = k.table.legal 6 by simp [Western.Table.legal,h2,h4]]
  exact p6 s a

private theorem words_test {s a : Nat} (k : Kind) (h : Nat) (hs : s<256) (ha : a<32) :
    (words k h).testBit (32*s+a) = (k.table.legal h).testBit (bump s a) := by
  have hslice := slices k h (s/32) (by omega) ⟨s%32,by omega⟩ ⟨a,ha⟩
  dsimp only at hslice
  rwa [show 32*(s/32)+s%32=s by omega] at hslice

def licensed (k : Kind) (b h : Nat) : Bool :=
  if k = .plain then gate b h
  else (k.table.legal h).testBit (fingerprint (eastSum b))

theorem vector_exact {z h a : Nat} (k : Kind) (ha : a < 8192) :
    (vectorBy k (tailSig z) h).testBit a = licensed k (2^13*z+a) h := by
  rw [vectorBy,licensed]
  by_cases hp : k = .plain
  · rw [ite_eq_left hp,ite_eq_left hp]
    exact gateVector_exact ha
  rw [ite_eq_right hp,ite_eq_right hp,repeats_eq,
    tile_bit (Nat.mod_lt _ (Nat.two_pow_pos 32)) 256 a (by omega),
    Nat.testBit_mod_two_pow,decide_eq_true (by omega : a%32<32),Bool.true_and,
    Nat.testBit_shiftRight,words_test k h (tailSig_lt z) (by omega),
    bump_eq ha z]

#print axioms vector_exact

end LangtonsAnt.Twelve.Energy

