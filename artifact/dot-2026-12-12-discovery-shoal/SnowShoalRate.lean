import SnowShoal

/-!
# Partition into solvent short blocks, with a partial-block bound

The basic cases are O, FOO, FFOO, FFFOOO, FFFOOFOO,
FFFOOFFOO, plus the paired-triple case FFFOOFFFOOO.
A partial block may stop after either triple.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
open Ink Survey

variable {s : State} {T t n : Nat}

theorem discover (h : First s t) : reach s (t+1)=reach s t+1 := by
  unfold reach
  rw [advance,fresh_iff.mpr h] <;> rfl

theorem old (h : ¬First s t) : reach s (t+1)=reach s t := by
  have he : Survey.fresh s t=false := Bool.eq_false_iff.mpr (fun e => h (fresh_iff.mp e))
  unfold reach
  rw [advance,he] <;> rfl

theorem monotone (s : State) {t u : Nat} (h : t≤u) :
    reach s t≤reach s u ∧ reach s u≤reach s t+(u-t) := by
  have hl := gap s t (u-t)
  rw [Nat.add_sub_of_le h] at hl
  exact hl

structure Block (s : State) (T n : Nat) : Prop where
  pos : 0<n
  bounded : n≤11
  end_bound : 9*gain s T n≤5*n
  middle : ∀ r, r≤n → 9*gain s T r≤5*r+14

theorem block_of (hp : 0<n) (hn : n≤11)
    (he : 9*reach s (T+n)≤9*reach s T+5*n)
    (h : reach s (T+n)≤reach s T+3 ∨ reach s (T+5)=reach s T+3) : Block s T n := by
  refine ⟨hp,hn,by unfold gain;omega,?_⟩
  intro r hr
  have := monotone s (show T+r≤T+n by omega)
  have := gap s T r
  unfold gain
  by_cases hl : r≤5
  · have := monotone s (show T+r≤T+5 by omega)
    omega
  have := monotone s (show T+5≤T+r by omega)
  omega

set_option maxHeartbeats 1500000 in
theorem tile (h : Clean s T) : ∃ n, Block s T n := by
  have ht := Nat.le_refl T
  by_cases h₀ : First s T
  case neg =>
    have he := old h₀
    exact ⟨1,block_of (by omega) (by omega) (by omega) (.inl (by omega))⟩
  have v₁ := discover h₀
  by_cases h₁ : First s (T+1)
  case neg =>
    have v₂ : reach s (T+2)=reach s (T+1) := old h₁
    have v₃ : reach s (T+3)=reach s (T+2) := old (h.double ht h₀ h₁)
    exact ⟨3,block_of (by omega) (by omega) (by omega) (.inl (by omega))⟩
  have v₂ : reach s (T+2)=reach s (T+1)+1 := discover h₁
  by_cases h₂ : First s (T+2)
  case neg =>
    have v₃ : reach s (T+3)=reach s (T+2) := old h₂
    have v₄ : reach s (T+4)=reach s (T+3) := old (h.double (by omega) h₁ h₂)
    exact ⟨4,block_of (by omega) (by omega) (by omega) (.inl (by omega))⟩
  have hh := h.triple ht h₀ h₁ h₂
  obtain ⟨h₃,h₄⟩ := h.after_three ht hh
  have v₃ : reach s (T+3)=reach s (T+2)+1 := discover h₂
  have v₄ : reach s (T+4)=reach s (T+3) := old h₃
  have v₅ : reach s (T+5)=reach s (T+4) := old h₄
  have h₅' : reach s (T+5)=reach s T+3 := by omega
  by_cases h₅ : First s (T+5)
  case neg =>
    have v₆ : reach s (T+6)=reach s (T+5) := old h₅
    exact ⟨6,block_of (by omega) (by omega) (by omega) (.inr h₅')⟩
  have v₆ : reach s (T+6)=reach s (T+5)+1 := discover h₅
  by_cases h₆ : First s (T+6)
  case neg =>
    have v₇ : reach s (T+7)=reach s (T+6) := old h₆
    have v₈ : reach s (T+8)=reach s (T+7) := old (h.double (by omega) h₅ h₆)
    exact ⟨8,block_of (by omega) (by omega) (by omega) (.inr h₅')⟩
  have v₇ : reach s (T+7)=reach s (T+6)+1 := discover h₆
  by_cases h₇ : First s (T+7)
  case neg =>
    have v₈ : reach s (T+8)=reach s (T+7) := old h₇
    have v₉ : reach s (T+9)=reach s (T+8) := old (h.double (by omega) h₆ h₇)
    exact ⟨9,block_of (by omega) (by omega) (by omega) (.inr h₅')⟩
  have hh' := h.triple (by omega) h₅ h₆ h₇
  obtain ⟨h₈,h₉⟩ := h.after_three (by omega) hh'
  have h₁₀ := h.after_six ht hh hh'
  have v₈ : reach s (T+8)=reach s (T+7)+1 := discover h₇
  have v₉ : reach s (T+9)=reach s (T+8) := old h₈
  have v₁₀ : reach s (T+10)=reach s (T+9) := old h₉
  have v₁₁ : reach s (T+11)=reach s (T+10) := old h₁₀
  exact ⟨11,block_of (by omega) (by omega) (by omega) (.inr h₅')⟩

#print axioms discover
#print axioms old
#print axioms monotone
#print axioms block_of
#print axioms tile
end LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal

/-!
# The five-ninths bound for all clean windows
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
open Survey

variable {s : State} {T l n : Nat}

theorem split_gain (s : State) (T : Nat) (h : l≤n) :
    gain s T n=gain s T l+gain s (T+l) (n-l) := by
  have := gap s T l
  have := monotone s (show T+l≤T+n by omega)
  unfold gain
  rw [show T+l+(n-l)=T+n by omega]
  omega

theorem rate (h : Clean s T) (n : Nat) : 9*gain s T n≤5*n+14 := by
  induction n using Nat.strongRecOn generalizing T with
  | ind n ih =>
    obtain ⟨l,hl⟩ := tile h
    by_cases he : n≤l
    · exact hl.middle n he
    have hp := hl.pos
    have hx := hl.end_bound
    have hy := ih (n-l) (by omega) (h.tail (show T≤T+l by omega))
    rw [split_gain s T (show l≤n by omega)]
    omega

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 9*gain s T n≤5*n+14 := by
  obtain ⟨M,hM⟩ := eventually_clean hf
  exact ⟨M,fun _ ht => rate (hM.tail ht)⟩

#print axioms split_gain
#print axioms rate
#print axioms eventual
end LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
