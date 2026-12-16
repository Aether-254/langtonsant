import SignPulseTriples

/-!
# Sharp auxiliary alphabet for every two-sample spacing

A label may be *any* function of phase, including a function of
the delay pair. The upper bound needs just one small residue.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def cap (g : Nat) := if Triple (g%104) then 3 else if Bad (g%104) then 2 else 1

def bits (g : Nat) := if Triple (g%104) then 2 else if Bad (g%104) then 1 else 0

def tag (g i : Nat) := i % cap g

def Labels (g k : Nat) (label : Nat → Nat) : Prop :=
  (∀ i, i<104 → label i<k) ∧
  ∀ i j, i<104 → j<104 → PairEq g i j → label i=label j → i=j

variable {g i j k : Nat} {label : Nat → Nat}

theorem widths (g : Nat) : cap g=1 ∨ cap g=2 ∨ cap g=3 := by
  unfold cap;split
  · omega
  split <;> omega

theorem cap_pos (g : Nat) : 0<cap g := by have := widths g;omega

theorem diameter (h : i<j) (hj : j<104) (he : PairEq g i j) : j<i+cap g := by
  unfold cap
  split
  · have := (narrow h hj he.1).1
    omega
  next hn =>
    split
    · by_cases hh : i+1<j
      · exact (hn (triple_of_gap hh hj he)).elim
      omega
    next hb =>
      have := (spacing g).mpr hb i j he.1 he.2
      omega

theorem distinguished (h : i<j) (hj : j<104) (he : PairEq g i j) :
    tag g i≠tag g j := by
  have hd := diameter h hj he
  unfold tag
  rcases widths g with hw|hw|hw <;> rw [hw] at hd ⊢ <;> omega

theorem upper (hk : cap g≤k) : Labels g k (tag g) := by
  refine ⟨fun i _ => Nat.lt_of_lt_of_le (Nat.mod_lt i (cap_pos _)) hk,?_⟩
  intro i j hi hj he ht
  by_cases h : i<j
  · exact (distinguished h hj he ht).elim
  by_cases h : j<i
  · exact (distinguished h hi ⟨he.1.symm,he.2.symm⟩ ht.symm).elim
  omega

theorem lower (h : Labels g k label) : cap g≤k := by
  have sep (a b : Nat) (ha : a<b) (hb : b<104) (he : PairEq g a b) :
      label a ≠ label b := fun e => (Nat.ne_of_lt ha) (h.2 _ _ (by omega) hb he e)
  unfold cap
  split
  next hh =>
    obtain ⟨hi,h₀,h₁⟩ := triple_clash hh
    have h₂ : PairEq g (first (g%104)) (first (g%104)+2) :=
      ⟨h₀.1.trans h₁.1,h₀.2.trans h₁.2⟩
    have hu := h.1 (first (g%104)) (by omega)
    have hv := h.1 (first (g%104)+1) (by omega)
    have hw := h.1 _ hi
    have he := sep _ _ (by omega) (by omega) h₀
    have hf := sep _ _ (by omega) hi h₁
    have hg := sep _ _ (by omega) hi h₂
    omega
  split
  next hh =>
    obtain ⟨hi,he⟩ := clash hh
    have hu := h.1 (origin (g%104)) (by omega)
    have hv := h.1 _ hi
    have hh := sep _ _ (by omega) hi he
    omega
  have := h.1 0 (by decide)
  omega

theorem alphabet (g k : Nat) : (∃ label, Labels g k label) ↔ cap g≤k :=
  ⟨fun ⟨_,h⟩ => lower h, fun h => ⟨_,upper h⟩⟩

theorem binary (g b : Nat) : (∃ label, Labels g (2^b) label) ↔ bits g≤b := by
  rw [alphabet,bits,cap]
  have hh (h : 2≤b) : 4≤2^b := Nat.pow_le_pow_right (by decide : 0<2) h
  have hb : b=0 ∨ b=1 ∨ 2≤b := by omega
  rcases hb with rfl|rfl|hb
  · repeat' first | omega | split
  · repeat' first | omega | split
  have := hh hb
  repeat' first | omega | split

end LangtonsAnt.SignTrace.Pulse.Decode
