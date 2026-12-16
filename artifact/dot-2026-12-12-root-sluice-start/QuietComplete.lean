import QuietStartup

/-!
# Deterministic completion of an initial read prefix

The input x is a legal a-read prefix. Until the history is
full, append a correct prediction instead of dropping a bit.
Continue with the full-width replay from the resulting W-word.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Pigment.Ledger (tape model)
open Pigment.Prism (tree)
open Pigment.Scribe (guess)
open Lexicon (mark)
open Exact (reach)

def grow : Nat → List Bool → List Bool
  | 0, x => x
  | r+1, x => let y := grow r x; y++[guess y]

def time (W a : Nat) (x : List Bool) := W-a+reach W (grow (W-a) x)

variable {s : State} {W a n : Nat} {x : List Bool}

theorem forcing (hz : mark s W a n=0) (hn : a+n≤W) :
    tape s (a+n)=grow n (tape s a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm := (Lexicon.empty hz (Nat.lt_succ_self n)).1
    have hh := (predict s (by omega : a+n≤W)).mpr hm
    have ht := ih (TwoWay.zero hz (Nat.le_succ _)) (by omega)
    rw [←Nat.add_assoc,Pigment.Gloss.tape_succ,←hh,ht,grow]

theorem finish (ha : a≤W) (hz : mark s W a (W-a)=0) :
    readSuffix s W W=grow (W-a) (tape s a) := by
  have hh := forcing hz (by omega)
  rw [Nat.add_sub_of_le ha] at hh
  rwa [←Lexicon.repr,Nat.sub_self,run_zero]

theorem completed (hW : 0<W) (ha : a≤W) (hx : x∈tree a) :
    readSuffix (model x).toState W W=grow (W-a) x := by
  have ht := finish ha (quiet hW ha (Exact.model_initial hx).2.2.1)
  rwa [(Pigment.Gloss.sound hx).1] at ht

theorem legal (hW : 0<W) (ha : a≤W) (hx : x∈tree a) :
    grow (W-a) x∈tree W := by
  rw [←completed hW ha hx]
  exact Lexicon.physical _ _ _

theorem at_most (hW : 0<W) (ha : a≤W) (hz : mark s W a n=0) :
    n≤time W a (tape s a) := by
  by_cases hi : n<W-a
  · unfold time;omega
  have hp := finish ha (TwoWay.zero hz (by omega : W-a≤n))
  have ht := TwoWay.subzero hz (by omega : W-a+(n-(W-a))≤n)
  rw [Nat.add_sub_of_le ha] at ht
  have hh := Exact.upper hW (Nat.le_refl _) ht
  rw [hp] at hh
  unfold time
  omega

theorem lasting (hW : 0<W) (ha : a≤W) (hx : x∈tree a) :
    mark (model x).toState W a (time W a x)=0 := by
  have hc := (Exact.model_initial hx).2.2.1
  have hs := reached ha hc
  have hh := Exact.realized hW (Nat.le_refl W) hs (TwoWay.cost W)
  rw [completed hW ha hx] at hh
  rw [time,Lexicon.split,quiet hW ha hc,Nat.zero_add,Nat.add_sub_of_le ha]
  exact hh

theorem fixed (hW : 0<W) (ha : a≤W) (hx : x∈tree a) :
    mark (model x).toState W a n=0 ↔ n≤time W a x := by
  constructor
  · intro hz
    have hh := at_most hW ha hz
    rwa [(Pigment.Gloss.sound hx).1] at hh
  · exact TwoWay.zero (lasting hW ha hx)

theorem possible (hW : 0<W) (ha : a≤W) (hx : x∈tree a) :
    (∃ s : State, tape s a=x ∧ mark s W a n=0) ↔ n≤time W a x := by
  constructor
  · rintro ⟨s,rfl,hz⟩
    exact at_most hW ha hz
  · intro hn
    exact ⟨_,(Pigment.Gloss.sound hx).1,(fixed hW ha hx).mpr hn⟩

end LangtonsAnt.BlackCountBound.Sluice.Start
