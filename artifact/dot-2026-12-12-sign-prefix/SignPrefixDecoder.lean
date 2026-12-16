import SignPrefixSharp

/-!
# Runtime decoder with exact rejection

The known-standard promise is needed for a prediction, not to test
whether a finite count vector is compatible with a standard phase.
The decoder checks both unit steps and the complete packed word.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open LangtonsAnt.Onset (guide)
open BlackCountBound.Sluice.HueMarks (cost)

def Walk (H : Nat → Nat) (n : Nat) :=
  H 0=0 ∧ ∀ j∈List.range n, H (j+1)=H j+1 ∨ H (j+1)+1=H j

instance (H : Nat → Nat) (n : Nat) : Decidable (Walk H n) := by
  unfold Walk;infer_instance

def unpack (x : Nat) : Option Nat :=
  let i := slot x
  if i<104 ∧ word i 24=x then some i else none

def decode (H : Nat → Nat) : Option Nat :=
  if Walk H 24 then unpack (key H 24) else none

variable {H K : Nat → Nat} {n i x : Nat}

theorem steps (s : State) (n : Nat) : Walk (cost s) n := by
  refine ⟨rfl,?_⟩
  intro j _
  have he := difference s j
  unfold increment turnSign at he
  split at he <;> omega

theorem transport (he : Eql H K n) (hk : Walk K n) : Walk H n := by
  refine ⟨(he _ (Nat.zero_le _)).trans hk.1,?_⟩
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [he j (by omega),he (j+1) (by omega)]
  exact hk.2 j hj

theorem packed (he : Eql H K n) : key H n=key K n := by
  rw [key,key,exact_bits]
  intro j hj
  rw [down,down,he j (by omega),he (j+1) (by omega)]

theorem faithful (hh : Walk H n) (hk : Walk K n) :
    key H n=key K n ↔ Eql H K n := by
  refine ⟨?_,packed⟩
  rw [key,key,exact_bits]
  intro hd j hj
  induction j with
  | zero => rw [hh.1,hk.1]
  | succ j ih =>
    have hi := ih (by omega)
    have hl : j<n := by omega
    have ha := hh.2 j (List.mem_range.mpr hl)
    have hb := hk.2 j (List.mem_range.mpr hl)
    have he := hd j hl
    rw [down,down,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] at he
    omega

theorem unpack_iff : unpack x=some i ↔ i<104 ∧ word i 24=x := by
  constructor
  · unfold unpack
    dsimp only
    split
    next he =>
      intro hh
      cases hh
      exact he
    intro hh
    contradiction
  rintro ⟨hi,rfl⟩
  simp [unpack,inverse hi,hi]

theorem valid : decode H=some i ↔ i<104 ∧ Eql H (cost (run guide i)) 24 := by
  constructor
  · rw [decode]
    split
    next hh =>
      intro he
      obtain ⟨hi,hx⟩ := unpack_iff.mp he
      refine ⟨hi,(faithful hh (steps _ _)).mp ?_⟩
      rw [origin,hx]
    intro he
    contradiction
  rintro ⟨hi,he⟩
  have hw := transport he (steps _ _)
  rw [decode,ite_eq_left hw,unpack_iff,packed he,origin]
  exact ⟨hi,rfl⟩

theorem reject : decode H=none ↔ ∀ i, i<104 → ¬Eql H (cost (run guide i)) 24 := by
  constructor
  · intro he i hi hh
    rw [valid.mpr ⟨hi,hh⟩] at he
    contradiction
  intro hh
  cases he : decode H with
  | none => rfl
  | some i =>
    obtain ⟨hi,hw⟩ := valid.mp he
    exact (hh i hi hw).elim

end LangtonsAnt.SignTrace.Pulse.Prefix
