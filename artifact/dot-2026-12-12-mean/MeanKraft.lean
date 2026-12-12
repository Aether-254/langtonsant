import MeanFrame

/-!
# An integral average-length bound for a prefix-free code

No logarithms or probability library. At target length K, each leaf of
length n saves K+1−n slots of the binary level K. Short leaves fit this
many times (K+1−n ≤ 2^(K−n)); long leaves need no slot. The proof below
splits on the first bit rather than constructing the level explicitly.
-/

namespace LangtonsAnt.DiagonalStrip.Mean

variable {α : Type} {xs : List α} {C : α → List Bool}

def Separate (xs : List α) (C : α → List Bool) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ z w : List Bool, C a ++ z = C b ++ w → a = b

def lengths (xs : List α) (C : α → List Bool) := (xs.map (fun x => (C x).length)).sum

def branch (b : Bool) (xs : List α) (C : α → List Bool) :=
  xs.filter (fun a => (C a).head? == some b)

def tails (C : α → List Bool) (a : α) := (C a).tail

theorem branch_sep (b : Bool) (hs : Separate xs C) : Separate (branch b xs C) (tails C) := by
  intro x hx y hy z w he
  obtain ⟨hx, ha⟩ := List.mem_filter.mp hx
  obtain ⟨hy, hb⟩ := List.mem_filter.mp hy
  obtain ⟨x', h1⟩ := List.head?_eq_some_iff.mp (eq_of_beq ha)
  obtain ⟨y', h2⟩ := List.head?_eq_some_iff.mp (eq_of_beq hb)
  apply hs x hx y hy z w
  simp only [tails, h1, h2, List.tail_cons] at he
  rw [h1, h2, List.cons_append, List.cons_append, he]

theorem branch_sizes (hn : ∀ a ∈ xs, C a ≠ []) :
    xs.length = (branch false xs C).length + (branch true xs C).length ∧
    lengths xs C = xs.length + lengths (branch false xs C) (tails C) +
      lengths (branch true xs C) (tails C) := by
  induction xs with
  | nil => simp [lengths, branch]
  | cons a xs ih =>
    obtain ⟨h1,h2⟩ := ih (fun b hb => hn b (by simp [hb]))
    have hn' := hn a (by simp)
    cases h : C a with
    | nil => contradiction
    | cons b as =>
      unfold branch at h1 h2 ⊢
      unfold lengths tails at h2 ⊢
      simp only [List.length_tail] at h2
      cases b <;> simp [h] <;> omega

theorem binary_bound (hs : Separate xs C) (hx : xs.Nodup) (K : Nat) :
    xs.length * (K+1) ≤ 2^K + lengths xs C := by
  induction K generalizing xs C with
  | zero =>
    by_cases he : ∃ a ∈ xs, C a = []
    · obtain ⟨a, ha, he⟩ := he
      have hb : xs ⊆ [a] := by
        intro b hb
        have heq := hs a ha b hb (C b) [] (by simp [he])
        simp [heq]
      have hl := hx.length_le_of_subset hb
      simp at hl ⊢
      omega
    · have hn : ∀ a ∈ xs, C a ≠ [] := fun a ha he' => he ⟨a, ha, he'⟩
      have hl := (branch_sizes hn).2
      simp
      omega
  | succ K ih =>
    by_cases he : ∃ a ∈ xs, C a = []
    · obtain ⟨a, ha, he⟩ := he
      have hb : xs ⊆ [a] := by
        intro b hb
        have heq := hs a ha b hb (C b) [] (by simp [he])
        simp [heq]
      have hl := hx.length_le_of_subset hb
      have hmul := Nat.mul_le_mul_right (K+1+1) hl
      simp only [List.length_cons, List.length_nil] at hmul
      have hpow := Nat.lt_two_pow_self (n := K+1)
      omega
    · have hn : ∀ a ∈ xs, C a ≠ [] := fun a ha he' => he ⟨a, ha, he'⟩
      have hb (b : Bool) := ih (branch_sep b hs) (List.filter_sublist.nodup hx)
      have h0 := hb false
      have h1 := hb true
      obtain ⟨ha, hh⟩ := branch_sizes hn
      rw [Nat.mul_succ, Nat.pow_succ, hh]
      rw [ha, Nat.add_mul]
      omega

theorem mean_code (hs : Separate xs C) (hx : xs.Nodup) {K : Nat}
    (hc : lengths xs C ≤ xs.length*K) : xs.length ≤ 2^K := by
  have h := binary_bound hs hx K
  rw [Nat.mul_succ] at h
  omega

end LangtonsAnt.DiagonalStrip.Mean
