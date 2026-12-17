import SnowBreaker

/-!
# One-bit accounting for arbitrarily long intervening pairs

Debt zero permits the next triple to cost one unit. Debt one
requires that triple to repay a unit with four old queries.
A double carries the debt; a single or an old query clears it.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
open Ink Survey Squall Shoal

def due (b : Bool) : Nat := if b then 1 else 0

structure Chunk (s : State) (T : Nat) (b : Bool) (l : Nat) (c : Bool) : Prop where
  pos : 0<l
  short : l≤7
  small : gain s T l≤3
  price : 2*gain s T l+due b≤l+due c
  resume : c=true → Loaded s (T+l)

variable {s : State} {T l n : Nat} {b c : Bool}

theorem chunk (ht : 3≤T) (h : Clean s T) (hx : b=true → Loaded s T) :
    ∃ l c, Chunk s T b l c := by
  have hd : due b≤1 := by unfold due;split <;> omega
  have hv : due false=0 := rfl
  have hw : due true=1 := rfl
  have he := Nat.le_refl T
  by_cases h₀ : First s T
  case neg =>
    have := old h₀
    refine ⟨1,false,by omega,by omega,?_,?_,by simp⟩ <;> unfold gain <;> omega
  have v₁ := discover h₀
  by_cases h₁ : First s (T+1)
  case neg =>
    have v₂ : reach s (T+2)=reach s (T+1) := old h₁
    have v₃ : reach s (T+3)=reach s (T+2) := old (h.double he h₀ h₁)
    refine ⟨3,false,by omega,by omega,?_,?_,by simp⟩ <;> unfold gain <;> omega
  have v₂ : reach s (T+2)=reach s (T+1)+1 := discover h₁
  by_cases h₂ : First s (T+2)
  case neg =>
    have v₃ : reach s (T+3)=reach s (T+2) := old h₂
    have v₄ : reach s (T+4)=reach s (T+3) := old (h.double (by omega) h₁ h₂)
    refine ⟨4,b,by omega,by omega,?_,?_,fun hb => (hx hb).pairs h h₀ h₁ h₂⟩ <;>
      unfold gain <;> omega
  have hh := h.triple he h₀ h₁ h₂
  obtain ⟨h₃,h₄⟩ := h.after_three he hh
  have v₃ : reach s (T+3)=reach s (T+2)+1 := discover h₂
  have v₄ : reach s (T+4)=reach s (T+3) := old h₃
  have v₅ : reach s (T+5)=reach s (T+4) := old h₄
  cases b
  · refine ⟨5,true,by omega,by omega,?_,?_,fun _ => load ht hh⟩ <;> unfold gain <;> omega
  · obtain ⟨h₅,h₆⟩ := (hx rfl).repay hh
    have v₆ : reach s (T+6)=reach s (T+5) := old h₅
    have v₇ : reach s (T+7)=reach s (T+6) := old h₆
    refine ⟨7,false,by omega,by omega,?_,?_,by simp⟩ <;> unfold gain <;> omega

theorem Chunk.partial_bound (h : Chunk s T b l c) (hn : n≤l) :
    2*gain s T n+due b≤n+4 := by
  have hx := h.small
  have hd : due b≤1 := by unfold due;split <;> omega
  have := Survey.price s T n
  have := split_gain s T hn
  omega

theorem budget (ht : 3≤T) (h : Clean s T) (hx : b=true → Loaded s T) (n : Nat) :
    2*gain s T n+due b≤n+4 := by
  induction n using Nat.strongRecOn generalizing T b with
  | ind n ih =>
    obtain ⟨l,c,hl⟩ := chunk ht h hx
    by_cases he : n≤l
    · exact hl.partial_bound he
    have ha := hl.pos
    have hb := hl.price
    have hc := ih (n-l) (by omega) (show 3≤T+l by omega) (h.tail (by omega)) hl.resume
    rw [split_gain s T (show l≤n by omega)]
    omega

theorem half (ht : 3≤T) (h : Clean s T) (n : Nat) : 2*gain s T n≤n+4 :=
  budget (b:=false) ht h (by simp) n

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 2*gain s T n≤n+4 := by
  obtain ⟨M,hM⟩ := eventually_clean hf
  exact ⟨max M 3,fun _ ht => half (by omega) (hM.tail (by omega))⟩

#print axioms chunk
#print axioms Chunk.partial_bound
#print axioms budget
#print axioms half
#print axioms eventual
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breaker
