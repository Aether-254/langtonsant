import TiltView

/-!
# Trimming a parity-aligned white rectangle

If both edges have vertical arrival axis, the first visit to an edge
would go straight through it: on white, north goes east, south goes west.
The estimate uses only one halo column and no assumption on the board
outside the fresh region. At the terminal column only the first arrival
matters; the preceding position still lies strictly before that column.
-/
namespace LangtonsAnt.Oblique.Tilt
open EastExcursionReplay

variable {s : State} {o : Bool} {X B : Int}

def Window (s : State) (o : Bool) (X B : Int) : Prop :=
  ∀ t, X-2 ≤ advance o (run s t).pos → advance o (run s t).pos ≤ X+8 →
    B ≤ level o (run s t).pos ∧ level o (run s t).pos ≤ B+10

def Guard (s : State) (X B : Int) : Prop :=
  ∀ t, (∀ j, j < t → (run s j).pos.1 < X+8) →
    X-1 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+8 →
      B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+8

theorem untouched {p : Point} {t : Nat} (h : ∀ j, j < t → (run s j).pos ≠ p) :
    (run s t).board p = s.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change LangtonsAnt.flip (run s t).board (run s t).pos p = _
    rw [flip_other _ (Ne.symm (h t (by omega)))]
    exact ih (fun j hj => h j (by omega))

theorem edge_axis {t : Nat} (ha : B % 2 = axisParity s)
    (he : level o (run s t).pos = B ∨ level o (run s t).pos = B+10) :
    (run s t).dir.horizontal = false := by
  have hp := axisParity_run s t
  rw [← ha] at hp
  unfold axisParity at hp
  by_cases h : (run s t).dir.horizontal = true
  · rw [ite_eq_left h] at hp
    unfold level at he
    split at he <;> omega
  · exact Bool.eq_false_iff.mpr h

theorem straight {p q : Point} {d : Direction}
    (hv : d.horizontal = false) (hm : move p d = q)
    (ht : advance o p < X+8) (hx : X-1 ≤ advance o q) (hx' : advance o q ≤ X+8) :
    X-2 ≤ advance o p ∧ X-2 ≤ advance o (move q (turn false d)) ∧
      advance o (move q (turn false d)) ≤ X+8 ∧
      (level o p < level o q ∧ level o q < level o (move q (turn false d)) ∨
       level o (move q (turn false d)) < level o q ∧ level o q < level o p) := by
  subst q
  cases o <;> cases d <;>
    simp [advance,level,weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega

theorem trim (hw : Window s o X B) (ha : B % 2 = axisParity s)
    (h0 : advance o s.pos < X-2)
    (hf : ∀ p, X-2 ≤ advance o p → s.board p = false) :
    Guard (view o s) X (B+1) := by
  intro t ht hx hx'
  simp only [view_run,view_x,view_weight] at ht hx hx' ⊢
  have hh := hw t (by omega) hx'
  by_cases he : level o (run s t).pos = B ∨ level o (run s t).pos = B+10
  · obtain ⟨k,hk,hp,hfirst⟩ := least_witness
      (fun j => (run s j).pos = (run s t).pos) t rfl
    have hwhite : (run s k).board (run s k).pos = false := by
      rw [hp, untouched hfirst]
      exact hf _ (by omega)
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, run_zero] at hp
      rw [hp] at h0
      omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have hv' : (run s (j+1)).dir.horizontal = false := edge_axis ha (o := o) (by rw [hp]; exact he)
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    obtain ⟨hx₀,hx₁,hx₂,hs⟩ := straight hv' hm (ht j (by omega)) hx hx'
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hl := hw j hx₀ (by have := ht j (by omega); omega)
    have hr := hw (j+1+1) (by rw [hnext]; exact hx₁) (by rw [hnext]; exact hx₂)
    rw [hnext] at hr
    omega
  · omega

end LangtonsAnt.Oblique.Tilt
