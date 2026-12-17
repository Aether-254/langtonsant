import SnowTillerCarry

/-!
# Local half-rate blocks, with fresh black discoveries charged

Only the first three positions require a predecessor hypothesis.
No condition is imposed outside the actual window.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Squall Shoal Breaker Late

def Debt (s : State) (T : Nat) (b : Bool) : Prop :=
  b=true → readColor s T=false → Loaded s T

structure Piece (s : State) (T : Nat) (b : Bool) (l : Nat) (c : Bool) : Prop where
  pos : 0<l
  small : gain s T l≤3
  price : 2*gain s T l+due b≤l+4*marks s T l+due c
  resume : Debt s (T+l) c

variable {s : State} {T l n e : Nat} {b c : Bool}

theorem piece (ht : 3≤T) (h : Regular s T 3) (hx : Debt s T b) :
    ∃ l c, Piece s T b l c := by
  have hd : due b≤1 := by unfold due;split <;> omega
  have hv : due false=0 := rfl
  have hw : due true=1 := rfl
  have clear (i : Nat) : Debt s i false := by simp [Debt]
  by_cases hm : marks s T 3=0
  case neg =>
    have := Survey.price s T 3
    exact ⟨3,false,by omega,by omega,by omega,clear _⟩
  by_cases h₀ : First s T
  case neg =>
    have := old h₀
    refine ⟨1,false,by omega,?_,?_,clear _⟩ <;> unfold gain <;> omega
  have v₁ := discover h₀
  have c₀ := white hm (by omega) (by omega) h₀
  by_cases h₁ : First s (T+1)
  case neg =>
    have v₂ : reach s (T+2)=reach s (T+1) := old h₁
    have v₃ : reach s (T+3)=reach s (T+2) :=
      old (separated h₀ (h _ (by omega) (by omega) h₁))
    refine ⟨3,false,by omega,?_,?_,clear _⟩ <;> unfold gain <;> omega
  have v₂ : reach s (T+2)=reach s (T+1)+1 := discover h₁
  have c₁ := white hm (by omega) (by omega) h₁
  by_cases h₂ : First s (T+2)
  case neg =>
    have p₂ := h _ (by omega) (by omega) h₂
    have v₃ : reach s (T+3)=reach s (T+2) := old h₂
    have v₄ : reach s (T+4)=reach s (T+3) := old (separated h₁ p₂)
    refine ⟨4,b,by omega,?_,?_,fun hb => carry (by omega) (hx hb c₀) h₀ h₁ p₂ c₀ c₁⟩ <;>
      unfold gain <;> omega
  have hh : Triple s T := ⟨h₀,h₁,h₂,c₀,c₁,white hm (by omega) (by omega) h₂⟩
  obtain ⟨_,h₃,h₄⟩ := burst_end (by omega) hh
  have v₃ : reach s (T+3)=reach s (T+2)+1 := discover h₂
  have v₄ : reach s (T+4)=reach s (T+3) := old h₃
  have v₅ : reach s (T+5)=reach s (T+4) := old h₄
  cases b
  · refine ⟨5,true,by omega,?_,?_,fun _ _ => load ht hh⟩ <;> unfold gain <;> omega
  · obtain ⟨h₅,h₆⟩ := (hx rfl c₀).repay hh
    have v₆ : reach s (T+6)=reach s (T+5) := old h₅
    have v₇ : reach s (T+7)=reach s (T+6) := old h₆
    refine ⟨7,false,by omega,?_,?_,clear _⟩ <;> unfold gain <;> omega

/-- The only way a right fragment can earn the fourth unit is
    three new white sites. Its next query has a positive predecessor. -/
theorem terminal (ht : 3≤T) (hg : gain s T n≤3) (he : Prior s (T+n) → 0<e) :
    2*gain s T n+due b≤n+4*marks s T n+3+e := by
  have hd : due b≤1 := by unfold due;split <;> omega
  have hn := Survey.price s T n
  by_cases hx : n=3 ∧ gain s T n=3 ∧ marks s T n=0
  · obtain ⟨rfl,hv,hm⟩ := hx
    have := he (burst_end (by omega) (burst hv hm)).1
    omega
  omega

theorem charged (ht : 3≤T) (h : Regular s T n) (hx : Debt s T b)
    (he : Prior s (T+n) → 0<e) :
    2*gain s T n+due b≤n+4*marks s T n+3+e := by
  induction n using Nat.strongRecOn generalizing T b with
  | ind n ih =>
    by_cases hn : n≤3
    · exact terminal ht (Nat.le_trans (Survey.price s T n) hn) he
    obtain ⟨l,c,hl⟩ := piece ht (h.take (by omega)) hx
    by_cases hs : n≤l
    · have := hl.small
      have := split_gain s T hs
      exact terminal ht (by omega) he
    have hp := hl.pos
    have ha := hl.price
    have hi : l≤n := by omega
    have hu := ih (n-l) (by omega) (by omega) (h.tail hi) hl.resume
      (by rw [show T+l+(n-l)=T+n by omega]; exact he)
    rw [split_gain s T hi,split_marks s T hi]
    omega

theorem regular (ht : 3≤T) (h : Regular s T n) :
    2*gain s T n≤n+4*marks s T n+4 :=
  charged (b:=false) (e:=1) ht h (by simp [Debt]) (by simp)

theorem before (ht : 3≤T) (h : Regular s T n) (he : ¬Prior s (T+n)) :
    2*gain s T n≤n+4*marks s T n+3 :=
  charged (b:=false) (e:=0) ht h (by simp [Debt]) (by simp [he])

#print axioms piece
#print axioms terminal
#print axioms charged
#print axioms regular
#print axioms before
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
