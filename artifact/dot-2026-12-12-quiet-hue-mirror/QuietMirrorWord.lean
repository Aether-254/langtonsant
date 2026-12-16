import QuietHueMarks

/-!
# Reflecting the tape without changing the query pattern

Reflection together with color complementation is a symmetry of
the unrestricted read language. It may change finite support,
but only the collision relation and discovery count are used.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror
open Pigment
open Pigment.Ledger (tape)
open Pigment.Prism (span tree)
open HueMarks (Word Pattern replay)

def representative (w : Word) := if shade w then invert w else w

variable {s t u : State} {n : Nat} {w : Word}

theorem chain (h : Pattern s t n) (g : Pattern t u n) : Pattern s u n :=
  fun i hi j hj => (h i hi j hj).trans (g i hi j hj)

theorem discoveries (h : Pattern s t n) : Chronicle.total s n=Chronicle.total t n := by
  have hh (k : Nat) (hk : k≤n) : Chronicle.total s k=Chronicle.total t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Chronicle.advance,Chronicle.advance,HueMarks.discovered h (by omega : k<n),
        ih (by omega)]
  exact hh n (Nat.le_refl _)

theorem mirror (s : State) (n : Nat) : Pattern (RangePower.mirror s) s n := by
  intro i _ j _
  unfold RangePower.mirror
  rw [StripRow.view_run,StripRow.view_run]
  simp [StripRow.view,StripRow.point,StripRow.signed,Prod.ext_iff]

theorem reflected_word (h : w∈tree n) : invert w∈tree n := by
  obtain ⟨s,rfl⟩ := Prism.tree_iff.mp h
  rw [←mirrored]
  exact HueMarks.physical _ _

theorem reflected_span (h : w∈tree n) : span (invert w)=span w := by
  obtain ⟨s,rfl⟩ := Prism.tree_iff.mp h
  rw [←mirrored,Prism.length,Prism.length]
  exact discoveries (mirror _ _)

theorem included (h : w∈tree n) : representative w∈tree n := by
  unfold representative
  split
  · exact reflected_word h
  exact h

theorem same_span (h : w∈tree n) : span (representative w)=span w := by
  unfold representative
  split
  · exact reflected_span h
  rfl

theorem white (w : Word) : shade (representative w)=false := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem recovered (s : State) (n : Nat) : Pattern (replay (representative (tape s n))) s n := by
  unfold representative
  split
  · rw [←mirrored]
    exact chain (HueMarks.recovery _ _) (mirror _ _)
  exact HueMarks.recovery _ _

end LangtonsAnt.BlackCountBound.Sluice.HueMirror
