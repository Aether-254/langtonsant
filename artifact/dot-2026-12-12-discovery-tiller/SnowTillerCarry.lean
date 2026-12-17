import SnowTiller

/-!
# Local carry without any assumption on the future

The one-bit carry need only be usable when the next first
read is white. A fresh black within the first three queries
will pay for the entire fragment and erase the carry.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Late Squall Gust Shoal Breaker

variable {s : State} {xs : List Bool} {T i : Nat}

private theorem empty (s : State) (i : Nat) : Tail s i [] :=
  ⟨i,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem not_first (h : Tail s i xs) (hc : closes xs=true) : ¬First s i := by
  intro hf
  have := (h.forced hc).1
  rw [fresh_iff.mpr hf] at this
  contradiction

theorem two_old (ht : 2≤T) (hp : readColor s (T-1)=true)
    (c₀ : readColor s T=false) (f₁ : First s (T+1)) (c₁ : readColor s (T+1)=false)
    (p₂ : Prior s (T+2)) (c₄ : readColor s (T+4)=false)
    (f₄ : First s (T+4)) (f₅ : First s (T+5)) :
    readColor s (T+2)=true ∧ readColor s (T+3)=true := by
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
    exact (blocked f₁ p₂ c₂ he c₄ f₅).elim

private theorem stamp (ht : 2≤T) (h : Triple s T) (hx : Tail s T xs) :
    Tail s (T+5) (xs++[false,false,false,false,true]) := by
  obtain ⟨k,rfl⟩ : ∃ k, T=k+2 := ⟨T-2,by omega⟩
  obtain ⟨_,c₃,_,c₄⟩ := returns h
  have a := hx.extend.extend.extend.extend.extend
  rw [h.colors.1,h.colors.2.1,h.colors.2.2,c₃,c₄] at a
  simp only [List.append_assoc] at a
  exact a

set_option maxHeartbeats 1250000 in
theorem carry (ht : 2≤T) (hx : Loaded s T)
    (f₀ : First s T) (f₁ : First s (T+1)) (p₂ : Prior s (T+2))
    (c₀ : readColor s T=false) (c₁ : readColor s (T+1)=false)
    (c₄ : readColor s (T+4)=false) :
    Loaded s (T+4) := by
  have colors := two_old ht (hx.entry f₀ f₁) c₀ f₁ c₁ p₂ c₄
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

#print axioms two_old
#print axioms carry
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
