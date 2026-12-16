import QuietScar

/-!
# The stabilized intercept, or a single counterexample for every length

The limiting value of P(W,a)−W, when it exists, is the largest
first-scar index on the finite canonical dictionary, minus a.
If the offsets diverge, one fixed covered canonical seed stays
quiet starting at a for at least W+B transitions, for all
sufficiently large W for each B.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)
open Start (peak)
open Lexicon (mark)

def First (s : State) (j : Nat) := Scar s j ∧ ∀ i<j, ¬Scar s i

def Long (s : State) (a : Nat) :=
  ∀ B, ∃ T, ∀ W≥T, mark s W a (W+B)=0

variable {s : State} {f : FiniteState} {a W j B : Nat}

theorem eventual (a B : Nat) :
    (∃ T, ∀ W≥T, peak W a=W+B) ↔
      (∀ x∈tree a, ∃ j≤a+B, Scar (model x).toState j) ∧
      (∃ x∈tree a, First (model x).toState (a+B)) := by
  constructor
  · rintro ⟨T,h⟩
    have hu : ∀ W, offset W a≤a+B := by
      intro W
      have := mono (by omega : W≤W+T) a
      have := balance (W+T) a
      have := h (W+T) (by omega)
      omega
    have hx := (dictionary a _).mp hu
    let W := T+a+1
    have ho : offset W a=a+B := by
      have := balance W a
      have := h W (by unfold W;omega)
      omega
    obtain ⟨x,ht,_,hn⟩ := worst (by unfold W;omega : 0<W) (by unfold W;omega : a≤W)
    rw [ho] at hn
    have hb : ∀ j<a+B, ¬Scar (model x).toState j :=
      fun j hj hs => hn j hj (all_widths.mp hs W)
    obtain ⟨j,hj,hs⟩ := hx x ht
    have : ¬j<a+B := fun hj => hb j hj hs
    exact ⟨hx,x,ht,by rwa [←show j=a+B by omega],hb⟩
  · rintro ⟨h,x,hx,hs⟩
    have hu := (dictionary a _).mpr h
    by_cases hz : a+B=0
    · refine ⟨0,fun W _ => ?_⟩
      have := hu W
      have := balance W a
      omega
    have hn : ¬∃ j≤a+B-1, Scar (model x).toState j := by
      rintro ⟨j,hj,hc⟩
      exact hs.2 j (by omega) hc
    obtain ⟨T,ht⟩ := missed hn
    refine ⟨T+a+1,?_⟩
    intro W hW
    have hl : ¬offset W a≤a+B-1 := by
      intro hq
      obtain ⟨i,hi,he'⟩ := (model_bound (by omega : 0<W) (by omega : a≤W)).mp hq x hx
      exact ht W (by omega) i hi he'
    have := balance W a
    have := hu W
    omega

theorem survives (hc : Covered f a) (hn : ¬∃ j, Scar f.toState j) : Long f.toState a := by
  intro B
  have hh : ¬∃ j≤a+B, Scar f.toState j := by
    rintro ⟨j,_,hs⟩
    exact hn ⟨j,hs⟩
  obtain ⟨T,ht⟩ := missed hh
  refine ⟨T+a+1,?_⟩
  intro W hW
  rw [show W+B=W-a+(a+B) by omega]
  apply (quiet (by omega : 0<W) (by omega : a≤W) hc).mpr
  exact fun j hj => ht W (by omega) j (by omega)

theorem excess (h : Long s a) (B : Nat) :
    ∃ T, ∀ W≥T, W+B<peak W a := by
  obtain ⟨T,ht⟩ := h (B+1)
  refine ⟨T+1,?_⟩
  intro W hW
  have := Start.upper (by omega : 0<W) (ht W (by omega))
  omega

theorem divergent (h : Long s a) : ¬Bounded a := by
  rintro ⟨B,hb⟩
  obtain ⟨T,ht⟩ := excess h B
  exact Nat.not_lt_of_le (hb T) (ht T (Nat.le_refl _))

theorem failure (a : Nat) :
    ¬Bounded a ↔
      ∃ x∈tree a, (¬∃ j, Scar (model x).toState j) ∧ Long (model x).toState a := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro he
    apply hn
    apply (canonical a).mpr
    intro x hx
    apply Classical.byContradiction
    intro hf
    exact he ⟨x,hx,hf,survives (Exact.model_initial hx).2.2.1 hf⟩
  · rintro ⟨_,_,_,ht⟩
    exact divergent ht

end LangtonsAnt.BlackCountBound.Sluice.Scars
