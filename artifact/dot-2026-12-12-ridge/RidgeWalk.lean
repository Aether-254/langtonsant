import RidgeTape

namespace LangtonsAnt.Oblique.Ridge

/-- A successful inner excursion either contradicts the first-floor
conditions directly or hands its returned board to the next phase.
The unused top row, when present, is preserved by this excursion. -/
def Continuation (K : Board → Prop) (A Y : Int) (q N : Nat) : Exit → Prop
  | .bad => False
  | .clear => True
  | .back z h => ∀ (t : State) (m : Nat), m ≤ N → Stop t A Y m →
      At t A Y (q-1) h (V true) → Inner A Y t.board q z → K t.board → False

variable {A Y : Int} {s : State} {k h q z N n : Nat} {u : Bool} {K : Board → Prop}

theorem Continuation.weaken {v : Exit} {M : Nat} (h : Continuation K A Y q N v)
    (hm : M ≤ N) : Continuation K A Y q M v := by
  cases v with
  | bad | clear => exact h
  | back z j =>
    intro t m ht
    exact h t m (by omega)

theorem walk_sound
    (hp : 0 < q)
    (keep : ∀ (a : Board) (p : Point), p.1-A ≠ weight p-Y → K a → K (flip a p))
    (hs : Stop s A Y N) (ht : At s A Y k h (V u))
    (hi : Inner A Y s.board q z) (hk : K s.board)
    (hh : Continuation K A Y q N (walk q n z k h u)) : False := by
  induction n generalizing k h z s N u with
  | zero => exact hh
  | succ n ih =>
    have hle := ht.space hs
    rw [walk,ite_eq_right (by omega : ¬ 12 < k+h)] at hh
    by_cases hz : h = 0
    · have h7 := ht.floor hs hz
      rw [ite_eq_left (by simp [hz] : (h == 0) = true),ite_eq_right (by omega : ¬ k < 7)] at hh
      exact hh
    rw [ite_eq_right (by simp [hz] : ¬(h == 0) = true)] at hh
    by_cases hb : k < q
    · rw [ite_eq_left hb] at hh
      split at hh
      next he =>
        simp only [Bool.and_eq_true,beq_iff_eq] at he
        rw [Continuation,show q-1=k by omega] at hh
        apply hh s N (Nat.le_refl N) hs (by rw [←he.2];exact ht) hi hk
      · exact hh
    rw [ite_eq_right hb] at hh
    let e := u != z.testBit (index k h)
    let j := shift h e
    have hv : 0 < j := by
      have := ht.even hs
      unfold j shift
      split <;> omega
    have ha : At (step s) A Y k j (H e) := ht.side (by omega) (hi.read ht (by omega) hle)
    have hn := ht.start hs (by omega)
    have hs' := hs.next hn
    have hl := ha.space hs'
    have hn' := ha.start hs' hv
    have hi' := hi.bump ht hle
    have hj : j ≠ h := by unfold j shift; split <;> omega
    have hc : (step s).board (step s).pos = z.testBit (index k j) := by
      rw [hi'.read ha (by omega) hl]
      simp [Nat.testBit_two_pow_of_ne (by unfold index;omega : index k h ≠ index k j)]
    have hk' : K (step s).board := keep _ _ (by have := ht.col;have := ht.height;omega) hk
    have hk'' : K (step (step s)).board := keep _ _ (by have := ha.col;have := ha.height;omega) hk'
    have ht' := ha.rise (by omega) hv hc
    dsimp only at hh
    rw [ite_eq_right (by omega : ¬ 12 < k+j)] at hh
    exact ih (hs'.next hn') ht' (hi'.bump ha hl) hk'' (hh.weaken (by omega))

end LangtonsAnt.Oblique.Ridge
