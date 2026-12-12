import TiltTrim
import TiltMask
import BP161WhiteBarrierEight

/-!
# A local barrier whose initial window may also be black

Only the source column, the eight internal columns and the target
column are inspected. A visit arbitrarily far to the west does not
have to stay between the levels of the barrier.
-/
namespace LangtonsAnt.Oblique.Tilt
open WhiteBarrier

variable {s : State} {X B : Int} {good : Nat → Bool} {hs : List Int}

def Launch (good : Nat → Bool) (hs : List Int) :=
  ∀ b, good b = true → ∀ y ∈ hs, ∃ fuel, check 8 good fuel b 0 y .east = true

def Ready (X B : Int) (good : Nat → Bool) (s : State) :=
  ∃ b, Agree 8 X B s.board b ∧
    (if s.pos.1 < X then good b = true else
      ∃ fuel, check 8 good fuel b (s.pos.1-X) (weight s.pos-B) s.dir = true)

theorem ready_step (hc : Launch good hs) (hr : Ready X B good s) (hx : s.pos.1 < X+8)
    (hlevel : X-1 ≤ s.pos.1 → B ≤ weight s.pos ∧ weight s.pos ≤ B+8)
    (hlevel' : X-1 ≤ (step s).pos.1 → B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+8)
    (hentry : (step s).dir = .east → (step s).pos.1 = X → weight (step s).pos-B ∈ hs) :
    Ready X B good (step s) := by
  obtain ⟨b,ha,hb⟩ := hr
  by_cases hl : s.pos.1 < X
  · rw [ite_eq_left hl] at hb
    refine ⟨b,agree_left ha hl,?_⟩
    split
    · exact hb
    next hn =>
      have he : (step s).dir = .east ∧ (step s).pos.1 = X := by
        simp only [step,move_x] at hn ⊢
        cases hd : turn (s.board s.pos) s.dir <;>
          rw [hd] at hn <;> simp [dx] at hn ⊢ <;> omega
      rw [he.1,he.2,Int.sub_self]
      exact hc b hb _ (hentry he.1 he.2)
  · rw [ite_eq_right hl] at hb
    obtain ⟨fuel,hcheck⟩ := hb
    have hy := hlevel (by omega)
    have hw : InWindow 8 X B s.pos := ⟨by omega,hx,hy⟩
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [check,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at hcheck
      let c := b ^^^ 2 ^ idx (s.pos.1-X) (weight s.pos-B)
      have hnext : check 8 good fuel c ((step s).pos.1-X) (weight (step s).pos-B)
          (step s).dir = true := by
        simp only [c,step,move_x,move_y,ha s.pos hw]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        exact hcheck
      refine ⟨c,agree_flip (by decide) ha hw,?_⟩
      split
      next hwest =>
        have hx' : X-1 ≤ (step s).pos.1 := by
          change X-1 ≤ (move s.pos (step s).dir).1
          cases (step s).dir <;> simp [move] <;> omega
        have := hlevel' hx'
        exact check_west hnext (by omega) (by omega)
      · exact ⟨fuel,hnext⟩

theorem blocked {b : Nat} (h0 : s.pos.1 < X) (ha : Agree 8 X B s.board b)
    (hg : good b = true) (hc : Launch good hs) (hv : Covers 8 B s hs)
    (hw : Guard s X B) : ∀ t, (run s t).pos.1 < X+8 := by
  have live (t : Nat) : Ready X B good (run s t) ∧ ∀ j, j ≤ t → (run s j).pos.1 < X+8 := by
    induction t with
    | zero =>
      refine ⟨⟨b,ha,by rw [run_zero,ite_eq_left h0]; exact hg⟩,?_⟩
      intro j hj
      rw [show j = 0 by omega,run_zero]
      omega
    | succ t ih =>
      have hx := ih.2 t (by omega)
      have hu : (run s (t+1)).pos.1 ≤ X+8 := by
        change (move (run s t).pos (run s (t+1)).dir).1 ≤ X+8
        cases (run s (t+1)).dir <;> simp [move] <;> omega
      have hl := fun h => hw t (fun i hi => ih.2 i (by omega)) h (by omega)
      have hn := fun h => hw (t+1) (fun i hi => ih.2 i (by omega)) h hu
      have he : Ready X B good (run s (t+1)) := by
        apply ready_step hc ih.1 hx hl hn
        intro hd hnew
        have hprev : (run s t).pos.1 = X-1 := by
          change (move (run s t).pos (step (run s t)).dir).1 = X at hnew
          rw [hd] at hnew
          simp only [move] at hnew
          omega
        have hy := hl (by omega)
        have hy' := hn (by change X-1 ≤ (step (run s t)).pos.1; omega)
        have hp : weight (run s (t+1)).pos = weight (run s t).pos + 1 := by
          change weight (move (run s t).pos (step (run s t)).dir) = _
          rw [hd,move_y]; rfl
        apply hv (weight (run s (t+1)).pos) (by omega) (by omega)
        have hh := axisParity_run s (t+1)
        rw [axisParity,run_succ,hd] at hh
        exact hh
      refine ⟨he,?_⟩
      intro j hj
      by_cases h : j ≤ t
      · exact ih.2 j h
      rw [show j=t+1 by omega]
      by_cases hw' : (run s (t+1)).pos.1 < X
      · omega
      obtain ⟨c,ha',hh⟩ := he
      rw [ite_eq_right hw'] at hh
      obtain ⟨k,hk⟩ := hh
      exact inv_bound (n := 8) (good := good) (X := X) (B := B)
        ⟨c,k,ha',hk⟩ (hn (by omega))
  exact fun t => (live t).2 t (Nat.le_refl _)

end LangtonsAnt.Oblique.Tilt
