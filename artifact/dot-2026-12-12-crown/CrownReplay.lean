import CrownCheck

namespace LangtonsAnt.Oblique.Crown
open WhiteBarrier

variable {A Y : Int} {s : State} {b f : Nat} {m : Bool}

def Protected (A Y : Int) (s : State) := ¬above (s.pos.1-A) (weight s.pos-Y)
def Here (A Y : Int) (s : State) := focus (s.pos.1-A) (weight s.pos-Y)

def Admitted (A Y : Int) (s : State) :=
  ∃ b, Tracks A Y s.board b ∧
    if focus (s.pos.1-A) (weight s.pos-Y) then
      ∃ f, scan f b (s.pos.1-A) (weight s.pos-Y) s.dir false = true
    else masks.contains b = true

theorem enter (ha : Y%2 = axisParity (step s)) (hc : Protected A Y s)
    (hc' : Protected A Y (step s)) (hw : s.pos.1 < A+3)
    (hp : ¬Here A Y s) (hn : Here A Y (step s)) :
    port ((step s).pos.1-A) (weight (step s).pos-Y) (step s).dir := by
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  unfold axisParity at ha
  unfold Protected above at hc hc'
  unfold Here focus at hp hn
  unfold port
  rw [hm] at ha hn hc' ⊢
  cases hd : (step s).dir <;> rw [hd] at ha hn hc' <;>
    simp [move,weight,Direction.horizontal] at ha hn hc' hc hp ⊢ <;> omega

theorem scan_step (hc : Protected A Y s) (hp : Here A Y s)
    (hk : scan (f+1) b (s.pos.1-A) (weight s.pos-Y) s.dir m = true)
    (hb : Tracks A Y s.board b) :
    scan f (b ^^^ 2^addr (s.pos.1-A) (weight s.pos-Y))
      ((step s).pos.1-A) (weight (step s).pos-Y) (step s).dir
      (m || weight s.pos-Y == 5) = true := by
  unfold Here at hp
  rw [scan,ite_eq_right hc,ite_eq_left hp] at hk
  simp only [step,move_x,move_y,hb s.pos hp]
  rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
  rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
  exact hk

theorem no_marked (hroof : ∀ t, Protected A Y (run s t)) (hb : Tracks A Y s.board b)
    (hk : scan f b (s.pos.1-A) (weight s.pos-Y) s.dir true = true) : False := by
  induction f generalizing b s with
  | zero => contradiction
  | succ f ih =>
    have hc : Protected A Y s := hroof 0
    by_cases hp : Here A Y s
    · have hn := scan_step hc hp hk hb
      exact ih (s:=step s) (fun i => by
        have he : run (step s) i = run s (1+i) := (run_add s 1 i).symm
        rw [he]; exact hroof _) (hb.bump hp) hn
    · unfold Here at hp
      rw [scan,ite_eq_right hc,ite_eq_right hp] at hk
      contradiction

theorem avoid (h : Admitted A Y s) (hroof : ∀ t, Protected A Y (run s t))
    (hp : Here A Y s) : weight s.pos-Y ≠ 5 := by
  intro he
  obtain ⟨b,hb,hs⟩ := h
  unfold Here at hp
  rw [ite_eq_left hp] at hs
  obtain ⟨k,hk⟩ := hs
  cases k with
  | zero => contradiction
  | succ k =>
    have hc : Protected A Y s := hroof 0
    have hn := scan_step hc hp hk hb
    rw [show (false || weight s.pos-Y == 5) = true by simp [he]] at hn
    exact no_marked (s:=step s) (fun i => by
      have hh : run (step s) i = run s (1+i) := (run_add s 1 i).symm
      rw [hh]; exact hroof _) (hb.bump hp) hn

theorem advance (h : Admitted A Y s) (ha : Y%2 = axisParity (step s))
    (hroof : ∀ t, Protected A Y (run s t))
    (hw : s.pos.1 < A+3) (hn : (step s).pos.1 < A+3) :
    Admitted A Y (step s) := by
  have hc : Protected A Y s := hroof 0
  have hc' : Protected A Y (step s) := hroof 1
  have hi := avoid h hroof
  obtain ⟨b,hb,he⟩ := h
  by_cases hp : focus (s.pos.1-A) (weight s.pos-Y)
  · rw [ite_eq_left hp] at he
    obtain ⟨k,hk⟩ := he
    cases k with
    | zero => contradiction
    | succ k =>
      let c := b ^^^ 2^addr (s.pos.1-A) (weight s.pos-Y)
      have ht := scan_step hc hp hk hb
      rw [show (false || weight s.pos-Y == 5) = false by simp [hi hp]] at ht
      refine ⟨c,hb.bump hp,?_⟩
      split
      · exact ⟨k,ht⟩
      next hne =>
        cases k with
        | zero => contradiction
        | succ k =>
          rw [scan,ite_eq_right hc',ite_eq_right hne,ite_eq_right (by decide),
            ite_eq_right (by omega)] at ht
          exact ht
  · rw [ite_eq_right hp] at he
    refine ⟨b,hb.keep hp,?_⟩
    split
    next hf => exact ⟨24,start (enter ha hc hc' hw hp hf) he⟩
    · exact he

theorem obstruct {i : Nat} (h0 : s.pos.1 < A)
    (hf : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hx : ∀ j, j ≤ i → (run s j).pos.1 < A+3)
    (hroof : ∀ j, Protected A Y (run s j))
    (he : (run s i).pos.1 = A+2) (hy : weight (run s i).pos = Y+5) : False := by
  have roof (k t : Nat) : Protected A Y (run (run s k) t) := by
    rw [←run_add]; exact hroof _
  have h (j : Nat) (hj : j ≤ i) : Admitted A Y (run s j) := by
    induction j with
    | zero =>
      rw [run_zero]
      refine ⟨0,?_,?_⟩
      · intro p hp
        unfold focus at hp
        simp [hf p (by omega)]
      · rw [ite_eq_right (by unfold focus; omega)]
        decide
    | succ j ih =>
      exact advance (ih (by omega)) (ha.trans (axisParity_run s (j+1)).symm)
        (roof j) (hx j (by omega)) (hx (j+1) hj)
  exact avoid (h i (by omega)) (roof i) (by unfold Here focus;omega) (by omega)

end LangtonsAnt.Oblique.Crown
