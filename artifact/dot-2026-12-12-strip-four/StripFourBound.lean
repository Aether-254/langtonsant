import StripFourCuts

/-!
# Linear escape time from a four-column rectangle

A vertical move crosses one horizontal cut. The alternation of axes
loses at most one move at the ends. H rows give H−1 internal cuts.
-/

namespace LangtonsAnt.StripFour

def traffic (X B : Int) (s : State) (n : Nat) : Nat → Nat
  | 0 => 0
  | H+1 => traffic X B s n H + (word X (B+(H:Int)+1) s n).length

variable {X Y B : Int} {s : State} {H n : Nat}

theorem traffic_bound (hb : Band X s n) (B : Int) (H : Nat) :
    traffic X B s n H ≤ 21*H := by
  induction H with
  | zero => simp [traffic]
  | succ H ih =>
    have := crossings hb (B+(H:Int)+1)
    rw [traffic]
    omega

private theorem delta (X B : Int) (n H : Nat)
    (he : ∀ y, cross y s.pos.2 (step s).pos.2 ↔ y=Y) :
    traffic X B s (n+1) H = traffic X B (step s) n H +
      if B<Y ∧ Y≤B+(H:Int) then 1 else 0 := by
  induction H with
  | zero => simp [traffic]
  | succ H ih =>
    rw [traffic,traffic,ih,word]
    simp only [he]
    split <;> split <;> split <;> (try rw [List.length_cons]) <;> omega

private theorem no_delta (X B : Int) (n H : Nat) (he : (step s).pos.2=s.pos.2) :
    traffic X B s (n+1) H = traffic X B (step s) n H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [traffic,traffic,ih,word_same (by unfold cross; omega)]

theorem traffic_step (X : Int) (n : Nat) (h₀ : B≤s.pos.2 ∧ s.pos.2≤B+(H:Int))
    (h₁ : B≤(step s).pos.2 ∧ (step s).pos.2≤B+(H:Int)) :
    traffic X B s (n+1) H = traffic X B (step s) n H + if s.dir.horizontal then 1 else 0 := by
  cases hd : s.dir.horizontal with
  | false => exact no_delta X B n H (moves_horizontally hd)
  | true =>
    have h : (step s).pos.2=s.pos.2+1 ∨ (step s).pos.2=s.pos.2-1 := by
      cases hs : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hs,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    rcases h with hu|hu
    · rw [delta (s:=s) (Y:=(step s).pos.2) X B n H (by intro y; unfold cross; omega),
        ite_eq_left (by omega)]
      rfl
    · rw [delta (s:=s) (Y:=s.pos.2) X B n H (by intro y; unfold cross; omega),
        ite_eq_left (by omega)]
      rfl

theorem time_of_traffic (X : Int)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    n ≤ 2*traffic X B s n H + if s.dir.horizontal then 0 else 1 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have he := ih (s:=step s) (by
      intro i hi
      have h := hr (1+i) (by omega)
      rw [run_add] at h
      exact h)
    rw [heading_step] at he
    rw [traffic_step (s:=s) X n (hr 0 (by omega)) (hr 1 (by omega))]
    cases hd : s.dir.horizontal <;> simp [hd] at he ⊢ <;> omega

/-- H is the vertical coordinate span. Both endpoints of the n moves
are included in the rectangle. -/
theorem rectangle_moves (hb : Band X s n)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    n ≤ 42*H+1 := by
  have ht := traffic_bound hb B H
  have hc := time_of_traffic X hr
  split at hc <;> omega

/-- H is the number of rows; n counts positions. -/
theorem rectangle (hH : 0<H)
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3)
    (hr : ∀ i, i<n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) :
    n+40 ≤ 42*H := by
  cases n with
  | zero => omega
  | succ n =>
    have he := rectangle_moves (s:=s) (X:=X) (B:=B) (H:=H-1) (n:=n)
      (fun i hi => hb i (by omega))
      (fun i hi => by have := hr i (by omega); omega)
    omega

theorem escape (s : State) (X B : Int) (H : Nat) (hH : 0<H) :
    ∃ i, i≤42*H-40 ∧
      ((run s i).pos.1<X ∨ X+3<(run s i).pos.1 ∨
        (run s i).pos.2<B ∨ B+(H:Int)≤(run s i).pos.2) := by
  let N := 42*H-40
  by_cases h : ∀ i, i<N+1 →
      X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 ∧
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)
  · have he := rectangle (s:=s) (X:=X) (B:=B) (n:=N+1) hH
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
    unfold N at he
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripFour
