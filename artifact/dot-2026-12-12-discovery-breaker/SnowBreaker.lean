import SnowShoalRate

/-!
# The two old turns between pairs

Assume an FF-OO-FF fragment on a clean tail, entered just
after black. The intervening reads have to be black as well:
a white at the first forces a short return, and a white at
the second would strand a blocked opposite neighbor.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
open Ink Survey Late Squall Gust Shoal

variable {s : State} {xs : List Bool} {T i : Nat}

private theorem empty (s : State) (i : Nat) : Tail s i [] :=
  ⟨i,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem black_step (h : readColor s i=true) :
    (run s (i+1)).pos=move (run s i).pos (run s i).dir.left ∧
      (run s (i+1)).dir=(run s i).dir.left := by
  change move (run s i).pos (turn (readColor s i) (run s i).dir)=_ ∧
    turn (readColor s i) (run s i).dir=_
  rw [h]
  exact ⟨rfl,rfl⟩

private theorem not_first (h : Tail s i xs) (hc : closes xs=true) : ¬First s i := by
  intro hf
  have := (h.forced hc).1
  rw [fresh_iff.mpr hf] at this
  contradiction

theorem twin_turns (h : Clean s T) (hp : readColor s (T-1)=true)
    (f₀ : First s T) (f₁ : First s (T+1)) (o₂ : ¬First s (T+2))
    (f₄ : First s (T+4)) (f₅ : First s (T+5)) :
    readColor s (T+2)=true ∧ readColor s (T+3)=true := by
  have c₀ := h.light _ (Nat.le_refl T) f₀
  have c₁ := h.light _ (by omega) f₁
  have c₄ := h.light _ (by omega) f₄
  have n₀ := h.start
  have c₂ : readColor s (T+2)=true := by
    cases he : readColor s (T+2) with
    | true => rfl
    | false =>
      have a := (empty s (T-1)).extend
      rw [hp,show T-1+1=T by omega] at a
      have b := a.extend.extend.extend
      rw [c₀,c₁,he] at b
      have hb : Tail s (T+3) [true,false,false,false] := b
      have c₃ : readColor s (T+3)=false := (hb.forced (by decide)).2
      have c := hb.extend
      rw [c₃] at c
      have hc : Tail s (T+4) [false,false,false,false] := c.keep (by decide)
      exact (not_first hc (by decide) f₄).elim
  refine ⟨c₂,?_⟩
  cases he : readColor s (T+3) with
  | true => rfl
  | false =>
    exact (blocked f₁ (h.prior _ (by omega) o₂) c₂ he c₄ f₅).elim

private theorem stamp (ht : 2≤T) (h : Triple s T) (hx : Tail s T xs) :
    Tail s (T+5) (xs++[false,false,false,false,true]) := by
  obtain ⟨k,rfl⟩ : ∃ k, T=k+2 := ⟨T-2,by omega⟩
  obtain ⟨_,c₃,_,c₄⟩ := returns h
  have a := hx.extend.extend.extend.extend.extend
  rw [h.colors.1,h.colors.2.1,h.colors.2.2,c₃,c₄] at a
  simp only [List.append_assoc] at a
  exact a

#print axioms twin_turns
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker

/-!
# Repayment of a preceding three-site burst

Loaded at T records two conditional facts. They are needed
only when a new discovery pair or triple actually begins at
T. This allows an arbitrarily long sequence of intervening
pairs, and imposes nothing on the truncated last pair.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
open Ink Survey Late Squall Gust Shoal

structure Loaded (s : State) (T : Nat) : Prop where
  entry : First s T → First s (T+1) → readColor s (T-1)=true
  repay : Triple s T → ¬First s (T+5) ∧ ¬First s (T+6)

variable {s : State} {T i : Nat}

set_option maxHeartbeats 1250000 in
theorem Loaded.pairs (h : Clean s T) (hx : Loaded s T)
    (f₀ : First s T) (f₁ : First s (T+1)) (o₂ : ¬First s (T+2)) :
    Loaded s (T+4) := by
  have ht := h.start
  have c₁ := h.light _ (by omega) f₁
  have colors := twin_turns h (hx.entry f₀ f₁) f₀ f₁ o₂
  constructor
  · intro a b
    rw [show T+4-1=T+3 by omega]
    exact (colors a b).2
  intro h'
  obtain ⟨c₂,c₃⟩ := colors h'.one h'.two
  have a := (empty s (T+1)).extend.extend.extend
  rw [c₁,c₂,c₃] at a
  have b : Tail s (T+9) [false,true,true,false,false,false,false,true] :=
    stamp (T:=T+4) (by omega) h' a
  have hb : closes [false,true,true,false,false,false,false,true]=true := by decide
  have c₉ : readColor s (T+9)=true := (b.forced hb).2
  have c := b.extend
  rw [c₉] at c
  have d : Tail s (T+10) [true,true,false,false,false,false,true,true] := c.keep (by decide)
  exact ⟨not_first b hb,not_first d (by decide)⟩

theorem before_pair (h : Triple s (i+3)) (h' : Triple s (i+8)) :
    readColor s (i+1)=false := by
  have geom (p : Point) (d : Direction) :
      move (move (move (move p d) d.left) d.left.left) d.left.left.left=p := by
    cases p
    cases d <;> simp [move,Direction.left] <;> omega
  cases he : readColor s (i+1) with
  | false => rfl
  | true =>
    have h₁ : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
    obtain ⟨p₂,d₂⟩ := black_step he
    obtain ⟨p₃,d₃⟩ := black_step (predecessor (t:=i+1) h)
    obtain ⟨p₈,_⟩ := turn_left (t:=i+1) h
    rw [p₃,d₃,p₂,d₂,h₁,geom] at p₈
    exact (h'.one i (by omega) p₈.symm).elim

set_option maxHeartbeats 1500000 in
theorem load (ht : 3≤T) (h : Triple s T) : Loaded s (T+5) := by
  obtain ⟨i,rfl⟩ : ∃ i, T=i+3 := ⟨T-3,by omega⟩
  constructor
  · intro _ _
    rw [show i+3+5-1=i+7 by omega]
    exact (returns (t:=i+1) h).2.2.2
  intro h'
  have c₁ := before_pair (i:=i) h h'
  have c₂ := predecessor (t:=i+1) h
  have a := (empty s (i+1)).extend.extend
  rw [c₁,c₂] at a
  have b := stamp (T:=i+3) (by omega) h a
  have c : Tail s (i+13)
      [false,true,false,false,false,false,true,false,false,false,false,true] :=
    stamp (T:=i+8) (by omega) h' b
  have hc : closes [false,true,false,false,false,false,true,false,false,false,false,true]=true :=
    by decide
  have c₁₃ : readColor s (i+13)=true := (c.forced hc).2
  have d := c.extend
  rw [c₁₃] at d
  have e : Tail s (i+14) [false,true,false,false,false,false,true,true] := d.keep (by decide)
  exact ⟨not_first c hc,not_first e (by decide)⟩

#print axioms Loaded.pairs
#print axioms before_pair
#print axioms load
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
