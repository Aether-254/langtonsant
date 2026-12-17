import SnowSquallFixed

/-!
# A forced predecessor and the two old queries after a triple

A Triple requires three first-ever visits, all reading white.
At start t+2, the read at t+1 must have been black: otherwise
the third discovery would instead be a return to time t.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Gust
open Survey Ink Late Squall

variable {s : State} {t : Nat}

private theorem square (h₁ : readColor s (t+1)=false) (h₂ : readColor s (t+2)=false)
    (h₃ : readColor s (t+3)=false) : (run s (t+4)).pos=(run s t).pos := by
  have h (p : Point) (d : Direction) :
      move (move (move (move p d) d.right) d.right.right) d.right.right.right=p := by
    cases p
    cases d <;> simp [move,Direction.right] <;> omega
  have h₀ : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  obtain ⟨p₂,d₂⟩ := right_step h₁
  obtain ⟨p₃,d₃⟩ := right_step h₂
  obtain ⟨p₄,_⟩ := right_step h₃
  rw [p₄,p₃,d₃,p₂,d₂,h₀]
  exact h _ _

private theorem black_step (h : readColor s t=true) :
    (run s (t+1)).pos=move (run s t).pos (run s t).dir.left ∧
      (run s (t+1)).dir=(run s t).dir.left := by
  change move (run s t).pos (turn (readColor s t) (run s t).dir)=_ ∧
    turn (readColor s t) (run s t).dir=_
  rw [h]
  exact ⟨rfl,rfl⟩

theorem predecessor (h : Triple s (t+2)) : readColor s (t+1)=true := by
  cases hc : readColor s (t+1) with
  | true => rfl
  | false =>
    have he := square hc h.colors.1 h.colors.2.1
    exact (h.three t (by omega) he.symm).elim

theorem prior_pair (h : Triple s (t+2)) (hs : Safe s (t+1)) :
    ¬First s t ∧ ¬First s (t+1) := by
  have hc := predecessor h
  have hp := hs hc
  exact ⟨fun hf => blocked hf hp hc h.colors.1 h.colors.2.1 h.three,prior_not_first hp⟩

private theorem stamp (h : Triple s (t+2)) :
    Tail s (t+5) [true,false,false,false] := by
  have h₀ : Tail s (t+1) [] := ⟨t+1,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hh := h₀.extend.extend.extend.extend
  rw [predecessor h,h.colors.1,h.colors.2.1,h.colors.2.2] at hh
  exact hh

theorem returns (h : Triple s (t+2)) :
    (run s (t+5)).pos=(run s (t+1)).pos ∧ readColor s (t+5)=false ∧
    (run s (t+6)).pos=(run s (t+2)).pos ∧ readColor s (t+6)=true := by
  have hh := stamp h
  have c₅ : readColor s (t+5)=false := (hh.forced (by decide)).2
  have hx := hh.extend
  rw [c₅] at hx
  have hh' : Tail s (t+6) [false,false,false,false] := hx.keep (by decide)
  have c₆ : readColor s (t+6)=true := (hh'.forced (by decide)).2
  exact ⟨square (t:=t+1) h.colors.1 h.colors.2.1 h.colors.2.2,c₅,
    square (t:=t+2) h.colors.2.1 h.colors.2.2 c₅,c₆⟩

theorem old_pair (h : Triple s (t+2)) : ¬First s (t+5) ∧ ¬First s (t+6) := by
  obtain ⟨h₅,_,h₆,_⟩ := returns h
  exact ⟨fun hf => hf (t+1) (by omega) h₅.symm,fun hf => hf (t+2) (by omega) h₆.symm⟩

theorem turn_left (h : Triple s (t+2)) :
    (run s (t+7)).pos=move (run s (t+2)).pos (run s (t+2)).dir.left ∧
    (run s (t+7)).dir=(run s (t+2)).dir.left := by
  obtain ⟨_,c₅,h₆,c₆⟩ := returns h
  have he (d : Direction) : d.right.right.right.right=d := by cases d <;> rfl
  have hd : (run s (t+6)).dir=(run s (t+2)).dir := by
    rw [(right_step c₅).2,(right_step h.colors.2.2).2,(right_step h.colors.2.1).2,
        (right_step h.colors.1).2,he]
  have hx := black_step c₆
  rw [h₆,hd] at hx
  exact hx

#print axioms predecessor
#print axioms prior_pair
#print axioms returns
#print axioms old_pair
#print axioms turn_left
end LangtonsAnt.Oblique.Clock.Snow.Wake.Gust

/-!
# Non-overlap and spacing of triples

Two bursts five queries apart carry the head from the first
start back to its two-step predecessor after ten queries.
This excludes a third burst at that exact gap, whether or
not there are initial marks elsewhere.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Gust
open Survey Ink Squall

variable {s : State} {t T U V : Nat}

theorem corner (h : Triple s (t+2)) :
    move (run s (t+7)).pos (run s (t+7)).dir.left=(run s t).pos := by
  have he (p : Point) (d : Direction) :
      move (move (move (move p d) d.left) d.left.left) d.left.left.left=p := by
    cases p
    cases d <;> simp [move,Direction.left] <;> omega
  have h₀ : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  obtain ⟨p₂,d₂⟩ := black_step (predecessor h)
  obtain ⟨p₇,d₇⟩ := turn_left h
  rw [p₇,d₇,p₂,d₂,h₀]
  exact he _ _

theorem pair (ht : 2≤T) (h : Triple s T) (h' : Triple s (T+5)) :
    (run s (T+10)).pos=(run s (T-2)).pos := by
  obtain ⟨i,rfl⟩ : ∃ i, T=i+2 := ⟨T-2,by omega⟩
  rw [show i+2-2=i by omega]
  exact (turn_left (t:=i+5) h').1.trans (corner h)

theorem no_six (h : Triple s (t+2)) : ¬Triple s (t+8) := by
  intro h'
  have c₇ := predecessor (t:=t+6) h'
  have he := (black_step c₇).1.trans (corner h)
  exact h'.one t (by omega) he.symm

theorem spacing (ht : 2≤T) (h : Triple s T) (h' : Triple s U) (hu : T<U) :
    U=T+5 ∨ T+7≤U := by
  obtain ⟨i,rfl⟩ : ∃ i, T=i+2 := ⟨T-2,by omega⟩
  obtain ⟨h₅,h₆⟩ := old_pair h
  have hh : U=i+3 ∨ U=i+4 ∨ U=i+5 ∨ U=i+6 ∨ U=i+7 ∨ U=i+8 ∨ i+9≤U := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|hl
  · exact (h₅ h'.three).elim
  · exact (h₅ h'.two).elim
  · exact (h₅ h'.one).elim
  · exact (h₆ h'.one).elim
  · omega
  · exact (no_six h h').elim
  · omega

theorem density (ht : 2≤T) (h : Triple s T) (h' : Triple s U) (h'' : Triple s V)
    (hu : T<U) (hv : U<V) : T+12≤V := by
  have h₁ := spacing ht h h' hu
  have h₂ := spacing (by omega) h' h'' hv
  by_cases he : U=T+5 ∧ V=T+10
  · rw [he.1] at h'
    rw [he.2] at h''
    exact (h''.one (T-2) (by omega) (pair ht h h').symm).elim
  omega

#print axioms corner
#print axioms pair
#print axioms no_six
#print axioms spacing
#print axioms density
end LangtonsAnt.Oblique.Clock.Snow.Wake.Gust
