/-
  Round62.lean -- reconstructed 2026-11-23 (Round 63 session).

  The historical scratch directory `G:/TEMP/persist-c-20261123/` was absent at
  the start of Round 63.  This file reconstructs the *documented API* of the
  Round 62 module (arcAt / arcL / mult / ReturnStructure and the three kernel
  lemmas used by Round 63) directly from `LangtonsAnt.lean`.  It is not claimed
  to be byte-identical with the lost Round 62 file; it is re-audited here.
-/
import LangtonsAnt

namespace LangtonsAnt.Round62

open LangtonsAnt

/-- Directed arc taken at time `n`: (source cell, target cell). -/
def arcAt (s : State) (n : Nat) : Point × Point :=
  ((run s n).pos, (run s (n + 1)).pos)

/-- The first `N` arcs of the trajectory. -/
def arcL (s : State) (N : Nat) : List (Point × Point) :=
  (List.range N).map (fun n => arcAt s n)

/-- Indices of the first `N` steps at which arc `α` is used. -/
def occIdx (s : State) (N : Nat) (α : Point × Point) : List Nat :=
  (List.range N).filter (fun n => decide (arcAt s n = α))

/-- Multiplicity of an arc in the first `N` steps. -/
def mult (s : State) (N : Nat) (α : Point × Point) : Nat :=
  (occIdx s N α).length

/-- The Round-62 explicit form of steps 1--3 of the `r = 1` paper proof. -/
def ReturnStructure (s : State) (N : Nat) (α : Point × Point) : Prop :=
  ∀ n m k : Nat, n < m → m < k → k < N →
    arcAt s n = α → arcAt s m = α → arcAt s k = α →
    (∀ j, n < j → j < m → arcAt s j ≠ α) →
    (∀ j, m < j → j < k → arcAt s j ≠ α) →
    ((run s m).dir = (run s k).dir ∧
      (∀ j, m < j → j < k → (run s j).pos ≠ (run s m).pos))

/-! ## Basic direction and move facts -/

theorem move_inj (p : Point) {d₁ d₂ : Direction} (h : move p d₁ = move p d₂) :
    d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> simp_all [move] <;> omega

/-- At a fixed cell and fixed entry axis, `(colour, entry direction) ↦ turn`
is injective up to simultaneous flipping. -/
theorem turn_eq_iff_of_same_axis {c₁ c₂ : Bool} {d₁ d₂ : Direction}
    (h : d₁.horizontal = d₂.horizontal) :
    (turn c₁ d₁ = turn c₂ d₂) ↔ (d₁ = d₂ ↔ c₁ = c₂) := by
  cases d₁ <;> cases d₂ <;> cases c₁ <;> cases c₂ <;>
    simp_all [turn, Direction.left, Direction.right, Direction.horizontal]

theorem pos_succ_eq_move_turn (s : State) (n : Nat) :
    (run s (n + 1)).pos =
      move (run s n).pos
        (turn ((run s n).board (run s n).pos) (run s n).dir) := rfl

/-- If a cell is not visited during `[n, m)`, its colour is unchanged. -/
theorem board_eq_of_no_visit (s : State) {n m : Nat} (hnm : n ≤ m) {q : Point}
    (hno : ∀ j, n ≤ j → j < m → (run s j).pos ≠ q) :
    (run s m).board q = (run s n).board q := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases hnm' : n ≤ m
    · have hprev : (run s m).board q = (run s n).board q :=
        ih hnm' (fun j hj hlt => hno j hj (by omega))
      have hneq : (run s m).pos ≠ q := hno m (by omega) (by omega)
      have hstep : (run s (m + 1)).board q = (run s m).board q := by
        rw [run_succ]
        change flip (run s m).board ((run s m).pos) q = (run s m).board q
        simp [flip, Ne.symm hneq]
      rw [hstep, hprev]
    · have hnm_eq : n = m + 1 := by omega
      subst n
      rfl

/-- Between two visits to `q`, the colour of `q` flips exactly once (at the
first visit).  Hence at the second visit it is the opposite colour. -/
theorem board_ne_of_no_revisit (s : State) {n m : Nat} (hnm : n < m) {q : Point}
    (hpn : (run s n).pos = q)
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ q) :
    (run s m).board q ≠ (run s n).board q := by
  have hsucc : (run s (n + 1)).board q = !((run s n).board q) := by
    rw [run_succ]
    simp [step, flip, hpn]
  have hmid : (run s m).board q = (run s (n + 1)).board q := by
    apply board_eq_of_no_visit (s := s) (n := n + 1) (m := m) (q := q) (by omega)
    intro j hj hlt
    exact hno j (by omega) hlt
  rw [hmid, hsucc]
  cases (run s n).board q <;> simp

/-- P62 return law: two traversals of the same directed arc, with no revisit
of the source cell strictly between them, must have different entry directions. -/
theorem dir_ne_of_no_revisit (s : State) {n m : Nat} (hnm : n < m)
    (harc : arcAt s n = arcAt s m)
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ (run s n).pos) :
    (run s n).dir ≠ (run s m).dir := by
  have hsrc : (run s n).pos = (run s m).pos := congrArg Prod.fst harc
  have htgt : (run s (n + 1)).pos = (run s (m + 1)).pos := congrArg Prod.snd harc
  have hboard : (run s m).board ((run s n).pos) ≠ (run s n).board ((run s n).pos) :=
    board_ne_of_no_revisit s hnm rfl hno
  have hturn :
      turn ((run s n).board ((run s n).pos)) ((run s n).dir) =
      turn ((run s m).board ((run s n).pos)) ((run s m).dir) := by
    have h1 := pos_succ_eq_move_turn s n
    have h2 := pos_succ_eq_move_turn s m
    have hmove :
        move ((run s n).pos)
            (turn ((run s n).board ((run s n).pos)) ((run s n).dir)) =
        move ((run s n).pos)
            (turn ((run s m).board ((run s n).pos)) ((run s m).dir)) := by
      calc
        move ((run s n).pos)
            (turn ((run s n).board ((run s n).pos)) ((run s n).dir))
            = (run s (n + 1)).pos := h1.symm
        _ = (run s (m + 1)).pos := htgt
        _ = move ((run s m).pos)
            (turn ((run s m).board ((run s m).pos)) ((run s m).dir)) := h2
        _ = move ((run s n).pos)
            (turn ((run s m).board ((run s n).pos)) ((run s m).dir)) := by
              simp only [← hsrc]
    exact move_inj ((run s n).pos) hmove
  have haxis : (run s n).dir.horizontal = (run s m).dir.horizontal :=
    same_cell_same_axis s hsrc
  have hiff := (turn_eq_iff_of_same_axis (c₁ := (run s n).board ((run s n).pos))
      (c₂ := (run s m).board ((run s n).pos))
      (d₁ := (run s n).dir) (d₂ := (run s m).dir) haxis).mp hturn
  intro hd
  exact hboard ((hiff.mp hd).symm)

/-! ## Counting three occurrences -/

theorem occIdx_pairwise (s : State) (N : Nat) (α : Point × Point) :
    (occIdx s N α).Pairwise (fun a b => a < b) := by
  unfold occIdx
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_occIdx {s : State} {N n : Nat} {α : Point × Point} :
    n ∈ occIdx s N α ↔ n < N ∧ arcAt s n = α := by
  unfold occIdx
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro h
    exact ⟨h.1, of_decide_eq_true h.2⟩
  · intro h
    exact ⟨h.1, decide_eq_true h.2⟩

theorem exists_triple_of_three_le_length {β : Type} :
    ∀ {l : List β}, 3 ≤ l.length → ∃ x y z t, l = x :: y :: z :: t
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | a :: b :: c :: t, _ => ⟨a, b, c, t, rfl⟩

/-- From three occurrences of `α`, extract three *consecutive* occurrences,
with no `α` strictly between the first/second and second/third. -/
theorem exists_consecutive_triple_of_count_ge_three (s : State) (N : Nat)
    (α : Point × Point) (h : 3 ≤ mult s N α) :
    ∃ n m k, n < m ∧ m < k ∧ k < N ∧
      arcAt s n = α ∧ arcAt s m = α ∧ arcAt s k = α ∧
      (∀ j, n < j → j < m → arcAt s j ≠ α) ∧
      (∀ j, m < j → j < k → arcAt s j ≠ α) := by
  have hlen : 3 ≤ (occIdx s N α).length := h
  obtain ⟨n, m, k, t, hlist⟩ := exists_triple_of_three_le_length hlen
  have hpair := occIdx_pairwise s N α
  rw [hlist] at hpair
  have hnm : n < m := by
    have h1 := (List.pairwise_cons.mp hpair).1
    exact h1 m (by simp)
  have htailpair : (m :: k :: t).Pairwise (fun a b => a < b) :=
    (List.pairwise_cons.mp hpair).2
  have hmk : m < k := by
    have h1 := (List.pairwise_cons.mp htailpair).1
    exact h1 k (by simp)
  have hktpair : (k :: t).Pairwise (fun a b => a < b) :=
    (List.pairwise_cons.mp htailpair).2
  have hnk_mem : n ∈ occIdx s N α := by rw [hlist]; simp
  have hmk_mem : m ∈ occIdx s N α := by rw [hlist]; simp
  have hkk_mem : k ∈ occIdx s N α := by rw [hlist]; simp
  obtain ⟨hnN, hnα⟩ := (mem_occIdx).mp hnk_mem
  obtain ⟨hmN, hmα⟩ := (mem_occIdx).mp hmk_mem
  obtain ⟨hkN, hkα⟩ := (mem_occIdx).mp hkk_mem
  refine ⟨n, m, k, hnm, hmk, hkN, hnα, hmα, hkα, ?_, ?_⟩
  · intro j hnj hjm hjα
    have hjN : j < N := by omega
    have hjm_mem : j ∈ occIdx s N α := (mem_occIdx).mpr ⟨hjN, hjα⟩
    rw [hlist] at hjm_mem
    have hjne : j ≠ n := by omega
    rcases List.mem_cons.mp hjm_mem with hjeq | hjm_tail
    · omega
    · rcases List.mem_cons.mp hjm_tail with hjeq | hjk_tail
      · omega
      · have hlt : m < j := (List.pairwise_cons.mp htailpair).1 j hjk_tail
        omega
  · intro j hmj hjk hjα
    have hjN : j < N := by omega
    have hjm_mem : j ∈ occIdx s N α := (mem_occIdx).mpr ⟨hjN, hjα⟩
    rw [hlist] at hjm_mem
    rcases List.mem_cons.mp hjm_mem with hjeq | hjm_tail
    · omega
    · rcases List.mem_cons.mp hjm_tail with hjeq | hjk_tail
      · omega
      · rcases List.mem_cons.mp hjk_tail with hjeq | hjt
        · omega
        · have hlt : k < j := (List.pairwise_cons.mp hktpair).1 j hjt
          omega

/-- `ReturnStructure` forces arc multiplicity at most two. -/
theorem mult_le_two_of_return_structure (s : State) (N : Nat) (α : Point × Point)
    (hRS : ReturnStructure s N α) :
    mult s N α ≤ 2 := by
  by_cases hle : mult s N α ≤ 2
  · exact hle
  · have h3 : 3 ≤ mult s N α := by omega
    obtain ⟨n, m, k, hnm, hmk, hkN, hnα, hmα, hkα, hno1, hno2⟩ :=
      exists_consecutive_triple_of_count_ge_three s N α h3
    obtain ⟨hdir, hrevisit⟩ :=
      hRS n m k hnm hmk hkN hnα hmα hkα hno1 hno2
    have hne := dir_ne_of_no_revisit s hmk (by rw [hmα, hkα]) hrevisit
    exact False.elim (hne hdir)

end LangtonsAnt.Round62
