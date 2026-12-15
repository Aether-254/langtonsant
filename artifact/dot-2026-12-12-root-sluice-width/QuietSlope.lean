import QuietWiden

/-!
# At least unit increments of the quiet-length function

Widening by r adds at least r quiet transitions. Thus Q(W)−W
is nondecreasing. For restricted starts allow at most r extra
initial black sites on the wider side.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open Exact (Q restricted reach duration)
open Pigment.Ledger (Covered model)
open Lexicon (mark)

variable {V W C : Nat}

theorem origin : Q 0=0 := by
  obtain ⟨x,hx,he⟩ := Exact.maximum 0
  have hn := List.length_eq_zero_iff.mp (Pigment.Prism.width hx)
  subst x
  rw [←he,reach]
  cases TwoWay.cost 0 with
  | zero => rfl
  | succ F => rw [duration,ite_eq_right (by decide : ¬Exact.accepts []=true)]

theorem lower (hV : 0<V) (r : Nat) : Q V+r≤Q (V+r) := by
  obtain ⟨f,_,_,_,_,hc,_,hz,_⟩ := Exact.witness hV
  obtain ⟨g,_,_,hg⟩ := widen_finite hV hc hz r
  exact Exact.bounded (by omega) (Nat.le_refl _) hg

theorem linear (W : Nat) : W≤Q W := by
  by_cases h : W=0
  · rw [h];exact Nat.zero_le _
  have ht := lower (V:=1) (by decide) (W-1)
  rw [Exact.first.1,Nat.add_sub_of_le (by omega : 1≤W)] at ht
  exact ht

theorem monotone (h : V≤W) : Q V+(W-V)≤Q W := by
  by_cases hu : V=0
  · rw [hu,origin,Nat.sub_zero,Nat.zero_add]
    exact linear _
  have ht := lower (V:=V) (by omega) (W-V)
  rwa [Nat.add_sub_of_le h] at ht

theorem surplus (h : V≤W) : Q V-V≤Q W-W := by
  have := monotone h
  omega

theorem covered (hV : 0<V) (C : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤C ∧ Covered f V ∧
      mark f.toState V V (restricted V C)=0 := by
  obtain ⟨x,hx,he⟩ := Exact.attained V (Exact.pool V C)
  have ht : x∈Pigment.Prism.tree V :=
    Pigment.Prism.tree_iff.mpr ⟨_,(Pigment.Gloss.sound hx).1⟩
  exact ⟨model x,Pigment.Ledger.distinct _,(Pigment.Gloss.sound hx).2,
    (Exact.model_initial ht).2.2.1,(Exact.reachable hV ht).mpr (Nat.le_of_eq he.symm)⟩

theorem restricted_lower (hV : 0<V) (r C : Nat) :
    restricted V C+r≤restricted (V+r) (C+r) := by
  obtain ⟨f,_,hl,hc,hz⟩ := covered hV C
  obtain ⟨g,_,hh,hg⟩ := widen_finite hV hc hz r
  have hp : 0<V+r := by omega
  have hb : (g.run 0).black.length≤C+r := Nat.le_trans hh (Nat.add_le_add_right hl _)
  exact Exact.restricted_bound g hp hb (by rwa [Nat.zero_add])

end LangtonsAnt.BlackCountBound.Sluice.Width
