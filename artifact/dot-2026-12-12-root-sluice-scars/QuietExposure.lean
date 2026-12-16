import QuietSkew

/-!
# Exact finite-width search for a long unanswered white query

At a fixed prefix length a≤W, start the event counter at a
but start looking for exposed queries at time zero. A query j
is exposed when it is white and has no revisit in (j,j+W].
The corresponding eviction is charged on transition j+W.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)
open Start (peak)
open Lexicon (mark)

def offset (W a : Nat) := a+peak W a-W

variable {s : State} {f : FiniteState} {W a n K : Nat}

theorem floor (W a : Nat) : W≤peak W a := by
  by_cases h : 0<W
  · have hm := Start.mono h (Nat.zero_le a)
    have hu := Start.uncovered W 0
    omega
  omega

theorem balance (W a : Nat) : W+offset W a=a+peak W a := by
  have := floor W a
  unfold offset
  omega

theorem base (W a : Nat) : a≤offset W a := by
  have := balance W a
  have := floor W a
  omega

theorem quiet (hW : 0<W) (ha : a≤W) (hc : Covered f a) :
    mark f.toState W a (W-a+n)=0 ↔ ∀ j<n, ¬Exposed f.toState j W := by
  rw [Exact.Stored.quiet hW (Start.stored ha hc)]
  constructor
  · intro h j hj he
    have hh := h (W-a+j) (by omega)
    rw [show a+(W-a+j)=j+W by omega] at hh
    exact (TwoWay.evicted _ hW _).mpr he hh
  · intro h i hi
    by_cases ht : a+i<W
    · exact Start.empty _ ht
    apply Classical.byContradiction
    intro he
    rw [show a+i=(a+i-W)+W by omega] at he
    exact h _ (by omega : a+i-W<n) ((TwoWay.evicted _ hW _).mp he)

theorem model_bound (hW : 0<W) (ha : a≤W) :
    offset W a≤K ↔
      ∀ x∈tree a, ∃ j≤K, Exposed (model x).toState j W := by
  have hb := balance W a
  constructor
  · intro hm x hx
    apply Classical.byContradiction
    intro hn
    have hh := (quiet hW ha (Exact.model_initial hx).2.2.1 (n:=K+1)).mpr
      (fun j hj h => hn ⟨j,by omega,h⟩)
    have hu := Start.upper hW hh
    omega
  · intro h
    obtain ⟨x,hx,he⟩ := Start.attains ha
    obtain ⟨j,hj,hh⟩ := h x hx
    have hz := Start.lasting hW ha hx
    rw [he,show peak W a=W-a+offset W a by omega] at hz
    have ht := (quiet hW ha (Exact.model_initial hx).2.2.1).mp hz
    have : ¬j<offset W a := fun hi => ht j hi hh
    omega

theorem budget (hW : 0<W) (ha : a≤W) :
    offset W a≤K ↔
      ∀ f : FiniteState, Covered f a → ∃ j≤K, Exposed f.toState j W := by
  constructor
  · intro hm f hc
    apply Classical.byContradiction
    intro hn
    have hh := (quiet hW ha hc (n:=K+1)).mpr
      (fun j hj h => hn ⟨j,by omega,h⟩)
    have hu := Start.upper hW hh
    have := balance W a
    omega
  · intro h
    exact (model_bound hW ha).mpr (fun _ hx => h _ (Exact.model_initial hx).2.2.1)

theorem worst (hW : 0<W) (ha : a≤W) :
    ∃ x∈tree a,
      Exposed (model x).toState (offset W a) W ∧
      ∀ j<offset W a, ¬Exposed (model x).toState j W := by
  obtain ⟨x,hx,he⟩ := Start.attains ha
  have hh := Start.lasting hW ha hx
  have hb := balance W a
  rw [he,show peak W a=W-a+offset W a by omega] at hh
  have hz := (quiet hW ha (Exact.model_initial hx).2.2.1).mp hh
  obtain ⟨j,hj,ht⟩ := (model_bound hW ha).mp (Nat.le_refl _) x hx
  have : ¬j<offset W a := fun hi => hz j hi ht
  exact ⟨x,hx,by rwa [←show j=offset W a by omega],hz⟩

end LangtonsAnt.BlackCountBound.Sluice.Scars
