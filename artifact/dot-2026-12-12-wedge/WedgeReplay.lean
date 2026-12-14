import WedgeMachine

namespace LangtonsAnt.Oblique.Wedge.Corner
open WhiteBarrier

variable {good : Nat → Bool} {A Y : Int} {s : State} {b : Nat}

def Admitted (good : Nat → Bool) (A Y : Int) (s : State) :=
  ∃ b, Tracks A Y s.board b ∧
    if focus (s.pos.1-A) (weight s.pos-Y) then
      ∃ f, scan good f b (s.pos.1-A) (weight s.pos-Y) s.dir = true
    else good b = true

theorem enter (ha : Y%2 = axisParity (step s))
    (hs : A-1 ≤ s.pos.1 → Y+1 ≤ weight s.pos)
    (hw : s.pos.1 < A+10)
    (hp : ¬focus (s.pos.1-A) (weight s.pos-Y))
    (hn : focus ((step s).pos.1-A) (weight (step s).pos-Y)) :
    (step s).dir = .south ∧ port ((step s).pos.1-A) (weight (step s).pos-Y) := by
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  unfold axisParity at ha
  rw [hm] at ha hn ⊢
  unfold focus at hp hn
  unfold port
  cases hd : (step s).dir <;> rw [hd] at ha hn <;>
    simp only [move,weight,Direction.horizontal,Bool.false_eq_true,↓reduceIte] at ha hn hs hp ⊢ <;>
    constructor <;> first | trivial | omega

theorem advance (hsafe : Safe good) (h : Admitted good A Y s) (ha : Y%2 = axisParity (step s))
    (hs : A-1 ≤ s.pos.1 → Y+1 ≤ weight s.pos)
    (hw : s.pos.1 < A+10) (hn : (step s).pos.1 < A+10) :
    Admitted good A Y (step s) := by
  obtain ⟨b,hb,he⟩ := h
  by_cases hp : focus (s.pos.1-A) (weight s.pos-Y)
  · have hy : weight s.pos-Y ≠ 0 := by unfold focus at hp;omega
    rw [ite_eq_left hp] at he
    obtain ⟨k,hk⟩ := he
    cases k with
    | zero => contradiction
    | succ k =>
      let c := b ^^^ 2^addr (s.pos.1-A) (weight s.pos-Y)
      have ht : scan good k c ((step s).pos.1-A) (weight (step s).pos-Y) (step s).dir = true := by
        rw [scan,ite_eq_left hp,ite_eq_right hy] at hk
        simp only [step,move_x,move_y,hb s.pos hp,c]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        exact hk
      refine ⟨c,hb.bump hp,?_⟩
      split
      · exact ⟨k,ht⟩
      next hne =>
        cases k with
        | zero => contradiction
        | succ k =>
          rw [scan,ite_eq_right hne,ite_eq_right (by omega)] at ht
          exact ht
  · rw [ite_eq_right hp] at he
    refine ⟨b,hb.keep hp,?_⟩
    split
    next hf =>
      obtain ⟨hd,he'⟩ := enter ha hs hw hp hf
      rw [hd]
      exact ⟨80,start hsafe he' he⟩
    · exact he

theorem obstruct (hsafe : Safe good) {i : Nat} (h0 : s.pos.1 < A)
    (hf : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hx : ∀ j, j ≤ i → (run s j).pos.1 < A+10)
    (hs : ∀ j, j < i → A-1 ≤ (run s j).pos.1 → Y+1 ≤ weight (run s j).pos)
    (he : A+5 ≤ (run s i).pos.1) (hy : weight (run s i).pos = Y) : False := by
  have h (j : Nat) (hj : j ≤ i) : Admitted good A Y (run s j) := by
    induction j with
    | zero =>
      rw [run_zero]
      refine ⟨0,?_,?_⟩
      · intro p hp
        unfold focus at hp
        simp [hf p (by omega)]
      · rw [ite_eq_right (by unfold focus; omega)]
        exact hsafe.1
    | succ j ih =>
      exact advance hsafe (ih (by omega)) (ha.trans (axisParity_run s (j+1)).symm)
        (hs j (by omega)) (hx j (by omega)) (hx (j+1) hj)
  obtain ⟨b,_,hr⟩ := h i (by omega)
  have hi := hx i (by omega)
  have hp : focus ((run s i).pos.1-A) (weight (run s i).pos-Y) := by unfold focus; omega
  rw [ite_eq_left hp] at hr
  obtain ⟨f,hf⟩ := hr
  cases f with
  | zero => contradiction
  | succ f =>
    rw [scan,ite_eq_left hp,ite_eq_left (by omega)] at hf
    have := of_decide_eq_true hf
    omega

end LangtonsAnt.Oblique.Wedge.Corner
