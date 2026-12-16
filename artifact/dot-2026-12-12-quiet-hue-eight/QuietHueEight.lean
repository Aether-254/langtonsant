import QuietEightLower

/-!
# The exact worst-case number of auxiliary bits for gaps ≤8

One fixed-width word for the entire bracket is allowed. The decoder
knows the two endpoint times, two four-count vectors, a parity/axis
clock and the requested snapshot time. It need only answer the
total Hamming count, not the full four-count vector. No absolute
positions or headings at either endpoint are included.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight

theorem Capacity.mono {a z K L : Nat} (h : Capacity a z K) (hle : K≤L) :
    Capacity a z L := by
  obtain ⟨d,hh⟩ := h
  refine ⟨d,fun f => ?_⟩
  obtain ⟨v,hv,he⟩ := hh f
  exact ⟨v,Nat.lt_of_lt_of_le hv hle,he⟩

theorem sufficient {a L b : Nat} (hl : L≤8) (hb : L-4≤b) :
    Capacity a (a+L) (2^b) :=
  (upper (a:=a) (z:=a+L) (by omega)).mono
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem necessary {L b : Nat} (hl : L≤8) (h : Capacity 6 (6+L) (2^b)) : L-4≤b := by
  by_cases hs : L≤4
  · omega
  have hh : L=5 ∨ L=6 ∨ L=7 ∨ L=8 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · by_cases hb : b≤0
    · have := lower_five (h.mono (Nat.pow_le_pow_right (by decide) hb))
      omega
    omega
  · by_cases hb : b≤1
    · have := lower_six (h.mono (Nat.pow_le_pow_right (by decide) hb))
      omega
    omega
  · by_cases hb : b≤2
    · have := lower_seven (h.mono (Nat.pow_le_pow_right (by decide) hb))
      omega
    omega
  · by_cases hb : b≤3
    · have := lower_eight (h.mono (Nat.pow_le_pow_right (by decide) hb))
      omega
    omega

theorem sharp_at_six {L b : Nat} (hl : L≤8) :
    Capacity 6 (6+L) (2^b) ↔ L-4≤b :=
  ⟨necessary hl,sufficient hl⟩

theorem minimum {L b : Nat} (hl : L≤8) :
    (∀ a, Capacity a (a+L) (2^b)) ↔ L-4≤b :=
  ⟨fun h => necessary hl (h 6),fun hb _ => sufficient hl hb⟩

end LangtonsAnt.BlackCountBound.Sluice.HueEight
