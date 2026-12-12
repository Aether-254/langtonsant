import DwellPair

/-!
# Irreversible records in a strip

A credit loss is either an initially black vertical cell erased,
or an initially white horizontal cell painted. Hence a bounded supply
of the former forces linearly many *new* black cells of one parity,
already at each time N, not just at a sequence of selected times.
-/

namespace LangtonsAnt.S120.Dwell

variable {s : State} {N q : Nat} {B : Int}

theorem in_footprint {p : Point} (hg : gained s N p) : p ∈ footprint s N := by
  apply Classical.byContradiction
  intro hp
  exact changed_of_gained hg (unvisited fun i hi he => hp
    ((mem_footprint s N p).mpr ⟨i,hi,he⟩))

def changes (s : State) (N : Nat) : List Point :=
  (footprint s N).filter (fun p => decide (s.board p ≠ (run s N).board p))

theorem mem_changes (s : State) (N : Nat) (p : Point) :
    p ∈ changes s N ↔ s.board p ≠ (run s N).board p := by
  simp only [changes, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Classical.byContradiction
  intro hp
  exact h (unvisited fun i hi he => hp ((mem_footprint s N p).mpr ⟨i,hi,he⟩))

theorem changes_nodup (s : State) (N : Nat) : (changes s N).Nodup :=
  List.filter_sublist.nodup (footprint_nodup s N)

theorem changes_lower (hs : inside s N B q) :
    N + 7*q ≤ 2 * (((changes s N).length + 12) * tot q Motif.weight) :=
  hamming_bound hs (fun p hg => (mem_changes s N p).mpr (changed_of_gained hg))

def newHorizontal (s : State) (N : Nat) : List Point :=
  (changes s N).filter fun p => !s.board p && !favorable s p

theorem mem_newHorizontal (s : State) (N : Nat) (p : Point) :
    p ∈ newHorizontal s N ↔
    s.board p = false ∧ (run s N).board p = true ∧ weight p % 2 ≠ axisParity s := by
  rw [newHorizontal, List.mem_filter, mem_changes]
  cases s.board p <;> cases (run s N).board p <;> simp [favorable]

theorem newHorizontal_nodup (s : State) (N : Nat) : (newHorizontal s N).Nodup :=
  List.filter_sublist.nodup (changes_nodup s N)

theorem loss_cases {p : Point} (hg : gained s N p) :
    (s.board p = true ∧ weight p % 2 = axisParity s) ∨ p ∈ newHorizontal s N := by
  rw [mem_newHorizontal]
  unfold gained credit favorable at hg
  rw [axisParity_run] at hg
  by_cases he : weight p % 2 = axisParity s <;>
    cases ha : s.board p <;> cases hb : (run s N).board p <;>
    simp [ha, hb, he] at hg ⊢

theorem paint_lower (hs : inside s N B q) (cs : List Point)
    (hc : ∀ p, s.board p = true → weight p % 2 = axisParity s → p ∈ cs) :
    N + 7*q ≤ 2 * ((cs.length + (newHorizontal s N).length + 12) * tot q Motif.weight) := by
  rw [← List.length_append]
  apply hamming_bound hs
  intro p hg
  rcases loss_cases hg with ⟨hb, hp⟩ | hp
  · exact List.mem_append_left _ (hc p hb hp)
  · exact List.mem_append_right _ hp

/-- A single additive constant suffices along the entire orbit. -/
theorem finite_paint (hf : FiniteSupport s.board) :
    ∃ c : Nat, ∀ N q : Nat, ∀ B : Int, inside s N B q →
      N + 7*q ≤ 2 * (((newHorizontal s N).length + c) * tot q Motif.weight) := by
  obtain ⟨cs, hc⟩ := hf
  refine ⟨cs.length + 12, fun N q B hs => ?_⟩
  rw [← Nat.add_assoc, Nat.add_comm (newHorizontal s N).length]
  exact paint_lower hs cs (fun p hp _ => hc p hp)

/-- In span twelve, at least (N−1206)/104 distinct sites differ between
the two endpoints of any N-step segment, even on an infinite background. -/
theorem changes_twelve (hs : inside s N B 6) :
    N ≤ 104 * (changes s N).length + 1206 := by
  have h := changes_lower hs
  rw [show tot 6 Motif.weight = 52 by decide +kernel] at h
  omega

end LangtonsAnt.S120.Dwell
