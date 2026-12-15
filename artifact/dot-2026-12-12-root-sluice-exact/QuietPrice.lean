import QuietInk

/-!
# Pricing events with per-window admissible starting keys

Only the first key of a putative quiet block of score+1
transitions must belong to the given dictionary. With a budget
C this is automatic if the board W steps before every such
block has at most C black sites. A bound on the initial black
count alone gives a first-quiet-block deadline, not this
stronger sliding condition.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Prism (tree)
open Lexicon (mark)

def price (W : Nat) := Q W+1

def Starts (s : State) (W a n : Nat) (D : List (List Bool)) :=
  ∀ i, i+(score W D+1)≤n → readSuffix s W (a+i)∈D

variable {s : State} {W a d n C K : Nat} {D : List (List Bool)}

theorem restricted_mono (W : Nat) (h : C≤K) : restricted W C≤restricted W K := by
  apply mono
  intro x hx
  obtain ⟨f,hf,ht⟩ := Pigment.Gloss.at_most.mp hx
  exact Pigment.Gloss.at_most.mpr ⟨f,Nat.le_trans hf h,ht⟩

theorem restricted_upper (W C : Nat) : restricted W C≤Q W := by
  apply mono
  intro x hx
  exact Pigment.Prism.tree_iff.mpr ⟨_,(Pigment.Gloss.sound hx).1⟩

theorem saturated (h : W≤C) : restricted W C=Q W :=
  Nat.le_antisymm (restricted_upper _ _) (restricted_mono _ h)

theorem deadline (hW : 0<W) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=C →
      mark f.toState W W d≠0) ↔ restricted W C<d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨f,hd,hc,hz⟩ := (by_count hW).mpr (Nat.le_of_not_lt hn)
    exact h f hd hc hz
  · intro hd f hn hc hz
    have hh := (by_count hW).mp ⟨f,hn,hc,hz⟩
    omega

theorem listed (hW : 0<W) (ha : W≤a) (h : Starts s W a n D) :
    ((n/(score W D+1) : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  have he : TwoWay.Covers s W a n (score W D+1) 0 [] := by
    intro i hi hz
    have hh := Nat.le_trans (upper hW (by omega) hz) (lower _ (h i hi))
    exact False.elim ((Nat.not_succ_le_self _) hh)
  have ht := TwoWay.dictionary hW ha (Nat.zero_le _) he
  rwa [TwoWay.fee,List.length_nil,Nat.zero_add] at ht

theorem envelope (f : FiniteState) (hW : 0<W) (ha : W≤a)
    (h : ∀ i, i+(restricted W C+1)≤n → (f.run (a+i-W)).black.length≤C) :
    ((n/(restricted W C+1) : Nat) : Int) ≤
      missCount f.toState W a n+evictionCount f.toState W a n := by
  apply listed hW ha
  intro i hi
  rw [←Lexicon.repr,←FiniteState.toState_run]
  exact Pigment.Gloss.completeness _ (h i hi) _

theorem event_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/price W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  listed hW ha (D:=tree W) (fun _ _ => Lexicon.physical _ _ _)

theorem paid_price (hW : 0<W) : 1≤price W ∧ price W≤TwoWay.cost W :=
  ⟨Nat.succ_le_succ (Nat.zero_le _),limit hW⟩

end LangtonsAnt.BlackCountBound.Sluice.Exact
