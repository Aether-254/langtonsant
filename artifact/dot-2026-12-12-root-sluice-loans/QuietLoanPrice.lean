import QuietTwin

/-!
# Pricing a matched pair by current stripe depth

Any two moves advance by at most one along either coordinate.
A return across depth D therefore takes at least 4D transitions
after rounding to a multiple of four. For a pair in one phase
the sum of the two gaps is at least 8D+8.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Loans
open BoardTrace (coord)

def depth (s : State) (b : Bool) (X : Int) (n : Nat) :=
  (coord b (run s n).pos-X).natAbs

variable {s : State} {b : Bool} {X : Int} {n i k j l W D : Nat}

theorem one (b : Bool) (p : Point) (d : Direction) :
    (coord b (move p d)-coord b p).natAbs≤1 := by
  cases d <;> cases b <;> simp [coord,move] <;> omega

theorem two (b : Bool) (p : Point) (d : Direction) (c : Bool) :
    (coord b (move (move p d) (turn c d))-coord b p).natAbs≤1 := by
  cases d <;> cases b <;> cases c <;> simp [coord,move,turn,Direction.left,Direction.right] <;> omega

theorem leg (s : State) (b : Bool) (n : Nat) :
    2*(coord b (run s n).pos-coord b s.pos).natAbs≤n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<2
    · rcases (by omega : n=0 ∨ n=1) with rfl|rfl
      · simp
      · have ht : (coord b (run s 1).pos-coord b s.pos).natAbs≤1 :=
          one b s.pos (step s).dir
        omega
    have ht := ih (n-2) (by omega)
    have hh : (coord b (run s n).pos-coord b (run s (n-2)).pos).natAbs≤1 := by
      have hv : (coord b (run (run s (n-2)) 2).pos-
          coord b (run s (n-2)).pos).natAbs≤1 :=
        two b (run s (n-2)).pos (step (run s (n-2))).dir
          ((step (run s (n-2))).board (step (run s (n-2))).pos)
      rwa [←run_add,Nat.sub_add_cancel (by omega : 2≤n)] at hv
    omega

theorem span (hi : i<n) (hj : n<j) (hx : coord b (run s i).pos=X)
    (hy : coord b (run s j).pos=X) (he : i%4=j%4) :
    4*depth s b X n≤j-i := by
  have ha := leg (run s i) b (n-i)
  have hb := leg (run s n) b (j-n)
  rw [←run_add,Nat.add_sub_of_le (by omega : i≤n),hx] at ha
  rw [←run_add,Nat.add_sub_of_le (by omega : n≤j),hy] at hb
  unfold depth
  omega

theorem separated (h : Pair s b X i k) : i+4≤k ∨ k+4≤i := by
  have he : i≠k := by
    intro hi
    exact h.distinct (by rw [hi])
  have := h.residue
  omega

theorem total (h : Returns s b X n i k j l) :
    4*depth s b X n≤j-i ∧ 4*depth s b X n≤l-k ∧
    8*depth s b X n+8≤(j-i)+(l-k) := by
  have hi := h.first.1
  have hk := h.second.1
  have hj := h.first.2.1
  have hl := h.second.2.1
  have e₁ := duration h.first
  have e₂ := duration h.second
  have e₀ := h.earlier.residue
  have h₁ := span hi hj h.earlier.left h.later.left e₁
  have h₂ := span hk hl h.earlier.right h.later.right e₂
  have h₃ := span hi hl h.earlier.left h.later.right (e₀.trans e₂)
  have h₄ := span hk hj h.earlier.right h.later.left (e₀.symm.trans e₁)
  have h₅ := separated h.earlier
  have h₆ := separated h.later
  omega

theorem long_one (h : Returns s b X n i k j l) :
    4*depth s b X n+4≤j-i ∨ 4*depth s b X n+4≤l-k := by
  have := (total h).2.2
  omega

theorem both (h : Returns s b X n i k j l) (hw : W<4*depth s b X n) :
    cacheMissBit s W j=true ∧ cacheMissBit s W l=true := by
  obtain ⟨ha,hb,_⟩ := total h
  exact ⟨miss h.first (by omega),miss h.second (by omega)⟩

theorem either_miss (h : Returns s b X n i k j l) (hw : W<4*depth s b X n+4) :
    cacheMissBit s W j=true ∨ cacheMissBit s W l=true := by
  rcases long_one h with hi|hk
  · exact Or.inl (miss h.first (by omega))
  · exact Or.inr (miss h.second (by omega))

end LangtonsAnt.BlackCountBound.Sluice.Loans
