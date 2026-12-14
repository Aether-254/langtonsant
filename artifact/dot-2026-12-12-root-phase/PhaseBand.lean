import RootUniform

/-!
# Each coordinate-parity class occurs at most once in four queries
-/

namespace LangtonsAnt.RangePower.Root.Phase
open Mouth (tally tally_step tally_progress)
noncomputable section

abbrev Hue := Bool × Bool

def hue (p : Point) : Hue := (decide (p.1%2=0),decide (p.2%2=0))

theorem same_hue (p q : Point) : hue p=hue q ↔ p.1%2=q.1%2 ∧ p.2%2=q.2%2 := by
  simp only [hue,Prod.ext_iff,decide_eq_decide]
  omega

private theorem weight_move (p : Point) (d : Direction) :
    weight (move p d)%2 = 1-weight p%2 := by
  cases d <;> simp only [weight,move] <;> omega

private theorem parity (p q : Point) (h : hue p=hue q) : weight p%2=weight q%2 := by
  have := (same_hue p q).mp h
  unfold weight
  omega

theorem change (s : State) : hue (step s).pos ≠ hue s.pos := by
  intro he
  have hh := parity _ _ he
  have hu : weight (step s).pos%2 = 1-weight s.pos%2 := weight_move s.pos (step s).dir
  omega

theorem change_two (s : State) : hue (step (step s)).pos ≠ hue s.pos := by
  have hh (p : Point) (d : Direction) (b : Bool) :
      hue (move (move p d) (turn b d)) ≠ hue p := by
    intro he
    have := (same_hue _ _).mp he
    cases d <;> cases b <;>
      simp only [move,turn,Direction.left,Direction.right,Bool.false_eq_true,
        ↓reduceIte] at this <;> omega
  exact hh s.pos (step s).dir ((step s).board (step s).pos)

theorem change_three (s : State) : hue (step (step (step s))).pos ≠ hue s.pos := by
  intro he
  have hh := parity _ _ he
  have hu (t : State) : weight (step t).pos%2 = 1-weight t.pos%2 := weight_move t.pos (step t).dir
  rw [hu,hu,hu] at hh
  omega

def freq (C : Hue) := tally (fun p => hue p=C)

theorem one_in_block (s : State) : freq (hue s.pos) s 4=1 := by
  unfold freq
  rw [tally_step,tally_step,tally_step,tally_step]
  simp [change s,change_two s,change_three s,tally,Mouth.times]

theorem class_cap (C : Hue) (s : State) (n : Nat) : 4*freq C s n ≤ n+3 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n=0
    · simp [hn,freq,tally,Mouth.times]
    by_cases he : hue s.pos=C
    · subst C
      have hu := one_in_block s
      by_cases h : n ≤ 4
      · have hv : freq (hue s.pos) s n ≤ freq (hue s.pos) s 4 := tally_progress _ _ h
        omega
      have hw : freq (hue s.pos) s (4+(n-4)) =
          freq (hue s.pos) s 4 + freq (hue s.pos) (run s 4) (n-4) :=
        Picket.Mesh.tally_add _ _ _ _
      rw [Nat.add_sub_of_le (by omega : 4 ≤ n)] at hw
      have hv := ih (n-4) (by omega) (run s 4)
      omega
    · have hh : freq C s n=freq C (step s) (n-1) := by
        cases n with
        | zero => contradiction
        | succ n => simp [freq,tally_step,he]
      have hu := ih (n-1) (by omega) (step s)
      omega

end
end LangtonsAnt.RangePower.Root.Phase
