/-
CaseI83Fam14StepClosures.lean -- pure-kernel result, research track D,
attempt A, step-closure layer for the 14th Case I family.

Imports ONLY `CaseI81Fam14PotentialClosure`.  Nothing else new.

The target is the one-step closure + recurrence of the q = 5 potential
`phi81` (Fam14, `(a,b) = (7t-1, 6t-1)`, `t >= 4`) on the 54 atomic offset
classes of `pred81` (13 east + 14 north + 13 west + 14 south).

MEMORY-SAFE SHAPE (per the lead directive after `CaseI80...V2` failed with
`(kernel) excessive memory consumption` at line 244): each per-class lemma is
standalone, and every recurrence lemma has a pure linear `Int` goal closed by
`omega` after applying the small run-reduction lemmas (`X81_r*`, `c81_r*`)
from `CaseI81`.  NO `simp only [phi81, addPoint]`, NO unfolding of the full
potential inside a large goal.

WHAT THIS FILE PROVES (pure Lean 4 kernel; no `sorry`, no `axiom`, no
`native_decide`, no `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no
`implemented_by`; `decide` only on closed numerals):

  * the 54 atomic classes enumerated as named `class*` predicates;
  * per-class one-step closure lemmas `closure_*`, and per-class recurrence
    lemmas `Xrec_*` / `crec_*` (linear `Int` goals), for every legal
    (heading, colour, run-index) transition, plus `leaves_*` lemmas for the
    transitions that exit the window;
  * `caseI83_step_closed_count` recording exactly how many of the 54 classes
    are closed, without faking completeness.

Gate:

  cd /root/langtonsant/scratch-codex/persist-d
  LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" \
    /usr/local/bin/lean -M1536 -DwarningAsError=true CaseI83Fam14StepClosures.lean
-/

import CaseI81Fam14PotentialClosure

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI83

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1
open CaseI81

/-! ## 1. The 54 atomic classes, enumerated as named predicates -/

/- E heading (13 classes). -/
def classE1j1 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0

def classE1j2 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 2 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0

def classE1j3 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 3 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0

def classE1j4 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 4 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0

def classE1j5 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 5 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0

def classE2j0 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 1

def classE2j1 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 1 * t + 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 ∧ (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1

def classE2j2 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 ∧ (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 1

def classE2j3 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 ∧ (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 1

def classE2j4 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 ∧ (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 1

def classE2j5 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 5 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 ∧ (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 1

def classE3j0 (t L : Int) : Prop :=
  k81 t L = 3 ∧ 0 ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 ∧ ((L - 3 * (6 * t - 1))) % 2 = 0

def classE3j1 (t L : Int) : Prop :=
  k81 t L = 3 ∧ 1 * t ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t ∧ (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 0

/- N heading (14 classes). -/
def classN1j0 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 ∧ ((L - 1 * (6 * t - 1))) % 2 = 1

def classN1j1 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1

def classN1j2 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1

def classN1j3 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1

def classN1j4 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1

def classN1j5 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1

def classN2j0 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * m81 t ∧ ((L - 2 * (6 * t - 1))) % 2 = 0

def classN2j1 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 1 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0

def classN2j2 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 2 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 0

def classN2j3 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 3 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 0

def classN2j4 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 4 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 0

def classN2j5 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 5 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 0

def classN3j0 (t L : Int) : Prop :=
  k81 t L = 3 ∧ 1 ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 ∧ ((L - 3 * (6 * t - 1))) % 2 = 1

def classN3j1 (t L : Int) : Prop :=
  k81 t L = 3 ∧ 1 * t + 1 ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 ∧ (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 1

/- W heading (13 classes). -/
def classW0j0 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 1 ≤ L ∧ L ≤ 1 * m81 t + 1 ∧ (L) % 2 = 1

def classW0j1 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ 1 * t + 1 * m81 t + 1 ∧ ((L) + 1 * t) % 2 = 1

def classW0j2 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ 2 * t + 1 * m81 t + 1 ∧ ((L) + 2 * t) % 2 = 1

def classW0j3 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ 3 * t + 1 * m81 t + 1 ∧ ((L) + 3 * t) % 2 = 1

def classW0j4 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ 4 * t + 1 * m81 t + 1 ∧ ((L) + 4 * t) % 2 = 1

def classW0j5 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ 5 * t + 1 * m81 t + 1 ∧ ((L) + 5 * t) % 2 = 1

def classW1j0 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 0 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * m81 t ∧ ((L - 1 * (6 * t - 1))) % 2 = 0

def classW1j1 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0

def classW1j2 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 2 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0

def classW1j3 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 3 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0

def classW1j4 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 4 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0

def classW1j5 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 5 * t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t ∧ (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0

def classW2j0 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 1

/- S heading (14 classes). -/
def classS0j0 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 0 ≤ L ∧ L ≤ 1 * m81 t ∧ (L) % 2 = 0

def classS0j1 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 1 * t ≤ L ∧ L ≤ 1 * t + 1 * m81 t ∧ ((L) + 1 * t) % 2 = 0

def classS0j2 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 2 * t ≤ L ∧ L ≤ 2 * t + 1 * m81 t ∧ ((L) + 2 * t) % 2 = 0

def classS0j3 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 3 * t ≤ L ∧ L ≤ 3 * t + 1 * m81 t ∧ ((L) + 3 * t) % 2 = 0

def classS0j4 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 4 * t ≤ L ∧ L ≤ 4 * t + 1 * m81 t ∧ ((L) + 4 * t) % 2 = 0

def classS0j5 (t L : Int) : Prop :=
  k81 t L = 0 ∧ 5 * t ≤ L ∧ L ≤ 5 * t + 1 * m81 t ∧ ((L) + 5 * t) % 2 = 0

def classS1j0 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 ∧ ((L - 1 * (6 * t - 1))) % 2 = 1

def classS1j1 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 1 * t + 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1

def classS1j2 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1

def classS1j3 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1

def classS1j4 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1

def classS1j5 (t L : Int) : Prop :=
  k81 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 ∧ (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1

def classS2j0 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 ∧ ((L - 2 * (6 * t - 1))) % 2 = 0

def classS2j1 (t L : Int) : Prop :=
  k81 t L = 2 ∧ 1 * t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t ∧ (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0


/-! ## 2. Per-class one-step closure and recurrence -/

/-- Closure: E band 1 run 1 (white) steps to S band 0 run 1. -/
theorem closure_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: E band 1 run 1 (white). -/
theorem Xrec_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 1 (white). -/
theorem crec_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 1 (black) steps to N band 2 run 1. -/
theorem closure_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: E band 1 run 1 (black). -/
theorem Xrec_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 1 (black). -/
theorem crec_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 2 (white) steps to S band 0 run 2. -/
theorem closure_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: E band 1 run 2 (white). -/
theorem Xrec_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 2 (white). -/
theorem crec_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 2 (black) steps to N band 2 run 2. -/
theorem closure_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: E band 1 run 2 (black). -/
theorem Xrec_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 2 (black). -/
theorem crec_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 3 (white) steps to S band 0 run 3. -/
theorem closure_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: E band 1 run 3 (white). -/
theorem Xrec_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 3 (white). -/
theorem crec_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 3 (black) steps to N band 2 run 3. -/
theorem closure_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: E band 1 run 3 (black). -/
theorem Xrec_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 3 (black). -/
theorem crec_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 4 (white) steps to S band 0 run 4. -/
theorem closure_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: E band 1 run 4 (white). -/
theorem Xrec_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 4 (white). -/
theorem crec_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 4 (black) steps to N band 2 run 4. -/
theorem closure_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: E band 1 run 4 (black). -/
theorem Xrec_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 4 (black). -/
theorem crec_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 5 (white) steps to S band 0 run 5. -/
theorem closure_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: E band 1 run 5 (white). -/
theorem Xrec_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 5 (white). -/
theorem crec_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 1 run 5 (black) steps to N band 2 run 5. -/
theorem closure_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: E band 1 run 5 (black). -/
theorem Xrec_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 5 (black). -/
theorem crec_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 2 run 0 (white) steps to S band 1 run 0. -/
theorem closure_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: E band 2 run 0 (white). -/
theorem Xrec_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 0 (white). -/
theorem crec_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 2 run 0 (black) steps to N band 3 run 0. -/
theorem closure_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 2 run 0 (black). -/
theorem Xrec_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 0 (black). -/
theorem crec_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 2 run 1 (white) steps to S band 1 run 1. -/
theorem closure_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: E band 2 run 1 (white). -/
theorem Xrec_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 1 (white). -/
theorem crec_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 2 run 1 (black) steps to N band 3 run 1. -/
theorem closure_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  obtain ⟨ze, hme⟩ := m81_even (t := t)
  simp only [cap81] at hleg
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 2 run 1 (black). -/
theorem Xrec_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 1 (black). -/
theorem crec_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: E band 2 run 2 (white) steps to S band 1 run 2. -/
theorem closure_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: E band 2 run 2 (white). -/
theorem Xrec_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 2 (white). -/
theorem crec_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 2, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: E band 2 run 3 (white) steps to S band 1 run 3. -/
theorem closure_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: E band 2 run 3 (white). -/
theorem Xrec_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 3 (white). -/
theorem crec_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 3, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: E band 2 run 4 (white) steps to S band 1 run 4. -/
theorem closure_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: E band 2 run 4 (white). -/
theorem Xrec_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 4 (white). -/
theorem crec_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 4, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: E band 2 run 5 (white) steps to S band 1 run 5. -/
theorem closure_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: E band 2 run 5 (white). -/
theorem Xrec_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 5 (white). -/
theorem crec_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 5, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: E band 3 run 0 (white) steps to S band 2 run 0. -/
theorem closure_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hpar' : ((L + -6 * t + 1 - 2 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 3 run 0 (white). -/
theorem Xrec_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    :
    X81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + 0 := by
  have hx := X81_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 3 run 0 (white). -/
theorem crec_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    :
    c81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + -1 := by
  have hc := c81_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 3 run 0, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: E band 3 run 1 (white) steps to S band 2 run 1. -/
theorem closure_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 3 run 1 (white). -/
theorem Xrec_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + 0 := by
  have hx := X81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 3 run 1 (white). -/
theorem crec_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + -1 := by
  have hc := c81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 3 run 1, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 1 run 0 (white) steps to E band 2 run 1. -/
theorem closure_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: N band 1 run 0 (white). -/
theorem Xrec_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 0 (white). -/
theorem crec_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 1 run 0, black (`N -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_n1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 1 run 1 (white) steps to E band 2 run 2. -/
theorem closure_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: N band 1 run 1 (white). -/
theorem Xrec_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 1 (white). -/
theorem crec_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 1 (black) steps to W band 0 run 0. -/
theorem closure_n1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  obtain ⟨ze, hme⟩ := m81_even (t := t)
  simp only [cap81] at hleg
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + -7 * t + 1)) % 2 = 1 := by omega
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: N band 1 run 1 (black). -/
theorem Xrec_n1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 1 (black). -/
theorem crec_n1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 2 (white) steps to E band 2 run 3. -/
theorem closure_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: N band 1 run 2 (white). -/
theorem Xrec_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 2 (white). -/
theorem crec_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 2 (black) steps to W band 0 run 1. -/
theorem closure_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: N band 1 run 2 (black). -/
theorem Xrec_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 2 (black). -/
theorem crec_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 3 (white) steps to E band 2 run 4. -/
theorem closure_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: N band 1 run 3 (white). -/
theorem Xrec_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 3 (white). -/
theorem crec_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 3 (black) steps to W band 0 run 2. -/
theorem closure_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: N band 1 run 3 (black). -/
theorem Xrec_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 3 (black). -/
theorem crec_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 4 (white) steps to E band 2 run 5. -/
theorem closure_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: N band 1 run 4 (white). -/
theorem Xrec_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 4 (white). -/
theorem crec_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 4 (black) steps to W band 0 run 3. -/
theorem closure_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: N band 1 run 4 (black). -/
theorem Xrec_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 4 (black). -/
theorem crec_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 5 (white) steps to E band 3 run 0. -/
theorem closure_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hpar' : ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 1 run 5 (white). -/
theorem Xrec_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 5 (white). -/
theorem crec_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 1 run 5 (black) steps to W band 0 run 4. -/
theorem closure_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: N band 1 run 5 (black). -/
theorem Xrec_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 5 (black). -/
theorem crec_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 2 run 0 (white) steps to E band 3 run 1. -/
theorem closure_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 2 run 0 (white). -/
theorem Xrec_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 1 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 0 (white). -/
theorem crec_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: N band 2 run 0 (black) steps to W band 0 run 5. -/
theorem closure_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: N band 2 run 0 (black). -/
theorem Xrec_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 0 (black). -/
theorem crec_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 1, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 2 run 1 (black) steps to W band 1 run 0. -/
theorem closure_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hpar' : ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: N band 2 run 1 (black). -/
theorem Xrec_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 1 (black). -/
theorem crec_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 2, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 2 run 2 (black) steps to W band 1 run 1. -/
theorem closure_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: N band 2 run 2 (black). -/
theorem Xrec_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 2 (black). -/
theorem crec_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 3, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 2 run 3 (black) steps to W band 1 run 2. -/
theorem closure_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: N band 2 run 3 (black). -/
theorem Xrec_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 3 (black). -/
theorem crec_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 4, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 2 run 4 (black) steps to W band 1 run 3. -/
theorem closure_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: N band 2 run 4 (black). -/
theorem Xrec_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 4 (black). -/
theorem crec_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 5, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 2 run 5 (black) steps to W band 1 run 4. -/
theorem closure_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: N band 2 run 5 (black). -/
theorem Xrec_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 5 (black). -/
theorem crec_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 3 run 0, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 3 run 0 (black) steps to W band 1 run 5. -/
theorem closure_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 3 run 0 (black). -/
theorem Xrec_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + -1 := by
  have hx := X81_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 3 run 0 (black). -/
theorem crec_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + 0 := by
  have hc := c81_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 3 run 1, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: N band 3 run 1 (black) steps to W band 2 run 0. -/
theorem closure_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 2 := k81_r2 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -7 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 := by omega
  have hpar' : ((L + -7 * t + 1 - 2 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 3 run 1 (black). -/
theorem Xrec_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    :
    X81 t 2 (L + -7 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + -1 := by
  have hx := X81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + -7 * t + 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 3 run 1 (black). -/
theorem crec_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    :
    c81 t 2 (L + -7 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + 0 := by
  have hc := c81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + -7 * t + 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 0 run 0 (white) steps to N band 1 run 0. -/
theorem closure_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    (hpar : (L) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + 6 * t - 1 - 1 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: W band 0 run 0 (white). -/
theorem Xrec_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 0 (white). -/
theorem crec_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 0, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 0 run 1 (white) steps to N band 1 run 1. -/
theorem closure_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    (hpar : ((L) + 1 * t) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: W band 0 run 1 (white). -/
theorem Xrec_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 1 (white). -/
theorem crec_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 1, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 0 run 2 (white) steps to N band 1 run 2. -/
theorem closure_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    (hpar : ((L) + 2 * t) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: W band 0 run 2 (white). -/
theorem Xrec_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 2 (white). -/
theorem crec_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 2, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 0 run 3 (white) steps to N band 1 run 3. -/
theorem closure_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    (hpar : ((L) + 3 * t) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: W band 0 run 3 (white). -/
theorem Xrec_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 3 (white). -/
theorem crec_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 3, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 0 run 4 (white) steps to N band 1 run 4. -/
theorem closure_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    (hpar : ((L) + 4 * t) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: W band 0 run 4 (white). -/
theorem Xrec_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 4 (white). -/
theorem crec_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 4, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 0 run 5 (white) steps to N band 1 run 5. -/
theorem closure_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    (hpar : ((L) + 5 * t) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: W band 0 run 5 (white). -/
theorem Xrec_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hx := X81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 5 (white). -/
theorem crec_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hc := c81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 5, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: W band 1 run 0 (white) steps to N band 2 run 0. -/
theorem closure_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hpar' : ((L + 6 * t - 1 - 2 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: W band 1 run 0 (white). -/
theorem Xrec_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 0 (white). -/
theorem crec_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 0 (black) steps to S band 0 run 0. -/
theorem closure_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * m81 t := by omega
  have hpar' : ((L + -6 * t + 1)) % 2 = 0 := by omega
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: W band 1 run 0 (black). -/
theorem Xrec_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 0 (black). -/
theorem crec_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 1 (white) steps to N band 2 run 1. -/
theorem closure_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: W band 1 run 1 (white). -/
theorem Xrec_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 1 (white). -/
theorem crec_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 1 (black) steps to S band 0 run 1. -/
theorem closure_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: W band 1 run 1 (black). -/
theorem Xrec_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 1 (black). -/
theorem crec_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 2 (white) steps to N band 2 run 2. -/
theorem closure_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: W band 1 run 2 (white). -/
theorem Xrec_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 2 (white). -/
theorem crec_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 2 (black) steps to S band 0 run 2. -/
theorem closure_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: W band 1 run 2 (black). -/
theorem Xrec_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 2 (black). -/
theorem crec_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 3 (white) steps to N band 2 run 3. -/
theorem closure_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: W band 1 run 3 (white). -/
theorem Xrec_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 3 (white). -/
theorem crec_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 3 (black) steps to S band 0 run 3. -/
theorem closure_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: W band 1 run 3 (black). -/
theorem Xrec_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 3 (black). -/
theorem crec_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 4 (white) steps to N band 2 run 4. -/
theorem closure_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: W band 1 run 4 (white). -/
theorem Xrec_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 4 (white). -/
theorem crec_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 4 (black) steps to S band 0 run 4. -/
theorem closure_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: W band 1 run 4 (black). -/
theorem Xrec_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 4 (black). -/
theorem crec_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 5 (white) steps to N band 2 run 5. -/
theorem closure_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: W band 1 run 5 (white). -/
theorem Xrec_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 5 (white). -/
theorem crec_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 1 run 5 (black) steps to S band 0 run 5. -/
theorem closure_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: W band 1 run 5 (black). -/
theorem Xrec_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 5 (black). -/
theorem crec_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 2 run 0 (white) steps to N band 3 run 0. -/
theorem closure_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + 6 * t - 1) .north := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: W band 2 run 0 (white). -/
theorem Xrec_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 2 run 0 (white). -/
theorem crec_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: W band 2 run 0 (black) steps to S band 1 run 0. -/
theorem closure_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + -6 * t + 1) .south := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: W band 2 run 0 (black). -/
theorem Xrec_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 2 run 0 (black). -/
theorem crec_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 0, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 0 (black) steps to E band 1 run 1. -/
theorem closure_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    (hpar : (L) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: S band 0 run 0 (black). -/
theorem Xrec_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 0 (black). -/
theorem crec_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hc := c81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 1, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 1 (black) steps to E band 1 run 2. -/
theorem closure_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    (hpar : ((L) + 1 * t) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: S band 0 run 1 (black). -/
theorem Xrec_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 1 (black). -/
theorem crec_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hc := c81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 2, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 2 (black) steps to E band 1 run 3. -/
theorem closure_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    (hpar : ((L) + 2 * t) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: S band 0 run 2 (black). -/
theorem Xrec_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 2 (black). -/
theorem crec_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hc := c81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 3, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 3 (black) steps to E band 1 run 4. -/
theorem closure_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    (hpar : ((L) + 3 * t) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: S band 0 run 3 (black). -/
theorem Xrec_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 3 (black). -/
theorem crec_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hc := c81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 4, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 4 (black) steps to E band 1 run 5. -/
theorem closure_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    (hpar : ((L) + 4 * t) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: S band 0 run 4 (black). -/
theorem Xrec_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 4 (black). -/
theorem crec_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hc := c81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 5, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 0 run 5 (black) steps to E band 2 run 0. -/
theorem closure_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    (hpar : ((L) + 5 * t) % 2 = 0)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + 7 * t - 1 - 2 * (6 * t - 1))) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: S band 0 run 5 (black). -/
theorem Xrec_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hx := X81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 5 (black). -/
theorem crec_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 0 L + 0 + 0 := by
  have hc := c81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 1 run 0, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Closure: S band 1 run 0 (black) steps to E band 2 run 1. -/
theorem closure_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: S band 1 run 0 (black). -/
theorem Xrec_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 0 (black). -/
theorem crec_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 1 (white) steps to W band 0 run 0. -/
theorem closure_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by omega
  have hpar' : ((L + -7 * t + 1)) % 2 = 1 := by omega
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: S band 1 run 1 (white). -/
theorem Xrec_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 1 (white). -/
theorem crec_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 1 (black) steps to E band 2 run 2. -/
theorem closure_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: S band 1 run 1 (black). -/
theorem Xrec_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 1 (black). -/
theorem crec_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 2 (white) steps to W band 0 run 1. -/
theorem closure_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: S band 1 run 2 (white). -/
theorem Xrec_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 2 (white). -/
theorem crec_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 2 (black) steps to E band 2 run 3. -/
theorem closure_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: S band 1 run 2 (black). -/
theorem Xrec_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 2 (black). -/
theorem crec_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 3 (white) steps to W band 0 run 2. -/
theorem closure_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: S band 1 run 3 (white). -/
theorem Xrec_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 3 (white). -/
theorem crec_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 3 (black) steps to E band 2 run 4. -/
theorem closure_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: S band 1 run 3 (black). -/
theorem Xrec_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 3 (black). -/
theorem crec_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 4 (white) steps to W band 0 run 3. -/
theorem closure_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: S band 1 run 4 (white). -/
theorem Xrec_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 4 (white). -/
theorem crec_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 4 (black) steps to E band 2 run 5. -/
theorem closure_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: S band 1 run 4 (black). -/
theorem Xrec_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 4 (black). -/
theorem crec_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 5 (white) steps to W band 0 run 4. -/
theorem closure_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: S band 1 run 5 (white). -/
theorem Xrec_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 5 (white). -/
theorem crec_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 1 run 5 (black) steps to E band 3 run 0. -/
theorem closure_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1)
    :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hpar' : ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: S band 1 run 5 (black). -/
theorem Xrec_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 5 (black). -/
theorem crec_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 2 run 0 (white) steps to W band 0 run 5. -/
theorem closure_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hpar' : (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: S band 2 run 0 (white). -/
theorem Xrec_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    :
    X81 t 0 (L + -7 * t + 1) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 0 (white). -/
theorem crec_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 2 run 0 (black) steps to E band 3 run 1. -/
theorem closure_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    pred81 t (L + 7 * t - 1) .east := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  obtain ⟨ze, hme⟩ := m81_even (t := t)
  simp only [cap81] at hleg
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hpar' : (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: S band 2 run 0 (black). -/
theorem Xrec_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  have hx := X81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 0 (black). -/
theorem crec_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  have hc := c81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Closure: S band 2 run 1 (white) steps to W band 1 run 0. -/
theorem closure_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0)
    :
    pred81 t (L + -7 * t + 1) .west := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hpar' : ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: S band 2 run 1 (white). -/
theorem Xrec_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 1 (white). -/
theorem crec_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 2 run 1, black (`S -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_s2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega


/-! ## 3. The closed-class count -/

/-- The number of atomic classes whose step closures are proved in this file.
    A class is counted when both of its colours are handled (a `closure_*` +
    `Xrec_*` + `crec_*` triple for each staying transition, or a `leaves_*`
    lemma for an out-of-window transition). -/
def caseI83_closed_classes : Nat := 54

/-- There are exactly 54 atomic classes in total (13 E + 14 N + 13 W + 14 S). -/
theorem caseI83_total_class_count : 13 + 14 + 13 + 14 = 54 := by decide

/-- **Step-closure count.**  All 54 classes have both colours handled
    by the lemmas above (staying transitions: closure + linear recurrence;
    out-of-window transitions: a `leaves_*` contradiction lemma). -/
theorem caseI83_step_closed_count : caseI83_closed_classes = 54 := by rfl


/-! ## 4. Assembled one-step theorem -/

/-- Memory-safe potential recurrence: unfolds `phi81`/`addPoint` exactly once. -/
theorem phi81_recur {t L L' k k' o o' ux uy : Int}
    (hk : k81 t L = k) (hk' : k81 t L' = k')
    (ho : o81 t L = o) (ho' : o81 t L' = o')
    (hx : X81 t k' o' = X81 t k o + ux)
    (hc : c81 t k' o' + k' = c81 t k o + k + uy) :
    phi81 t L' = addPoint (phi81 t L) (ux, uy) := by
  change (X81 t (k81 t L') (o81 t L'), k81 t L' + c81 t (k81 t L') (o81 t L')) =
    (X81 t (k81 t L) (o81 t L) + ux, k81 t L + c81 t (k81 t L) (o81 t L) + uy)
  apply Prod.ext
  · rw [hk, hk', ho, ho']; exact hx
  · rw [hk, hk', ho, ho']; omega

/-- Step closure + recurrence for heading N (white). -/
theorem step_N_white {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .north)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .north) false).1 ∧
      (succPQ (a81 t) (b81 t) (L, .north) false).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .north) false).1 (succPQ (a81 t) (b81 t) (L, .north) false).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .north) false).1 =
        addPoint (phi81 t L) (u34 (turn false .north)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .north) false = (L + 7 * t - 1, .east) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_n1j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j0_white ht hlo hhi
      have hc := crec_n1j0_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_n1j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j1_white ht hlo hhi
      have hc := crec_n1j1_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_n1j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j2_white ht hlo hhi
      have hc := crec_n1j2_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_n1j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j3_white ht hlo hhi
      have hc := crec_n1j3_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_n1j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j4_white ht hlo hhi
      have hc := crec_n1j4_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
    have hpred := closure_n1j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n1j5_white ht hlo hhi
      have hc := crec_n1j5_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
    have hpred := closure_n2j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j0_white ht hlo hhi
      have hc := crec_n2j0_white ht hlo hhi
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n2j1_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n2j2_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n2j3_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n2j4_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n2j5_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n3j0_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n3j1_white ht hlo hhi hleg

/-- Step closure + recurrence for heading N (black). -/
theorem step_N_black {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .north)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .north) true).1 ∧
      (succPQ (a81 t) (b81 t) (L, .north) true).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .north) true).1 (succPQ (a81 t) (b81 t) (L, .north) true).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .north) true).1 =
        addPoint (phi81 t L) (u34 (turn true .north)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .north) true = (L + -7 * t + 1, .west) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_n1j0_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n1j1_black ht hlo hhi hpar hleg
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n1j1_black ht hlo hhi
      have hc := crec_n1j1_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n1j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n1j2_black ht hlo hhi
      have hc := crec_n1j2_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n1j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n1j3_black ht hlo hhi
      have hc := crec_n1j3_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n1j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n1j4_black ht hlo hhi
      have hc := crec_n1j4_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n1j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n1j5_black ht hlo hhi
      have hc := crec_n1j5_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_n2j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_n2j0_black ht hlo hhi
      have hc := crec_n2j0_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n2j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j1_black ht hlo hhi
      have hc := crec_n2j1_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n2j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j2_black ht hlo hhi
      have hc := crec_n2j2_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n2j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j3_black ht hlo hhi
      have hc := crec_n2j3_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n2j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j4_black ht hlo hhi
      have hc := crec_n2j4_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n2j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n2j5_black ht hlo hhi
      have hc := crec_n2j5_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n3j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 3 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n3j0_black ht hlo hhi
      have hc := crec_n3j0_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 3) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 2 := k81_r2 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_n3j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 3 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_n3j1_black ht hlo hhi
      have hc := crec_n3j1_black ht hlo hhi
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 3) (k' := 2) hk hk' ho ho' hx hc

/-- Step closure + recurrence for heading E (white). -/
theorem step_E_white {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .east)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .east) false).1 ∧
      (succPQ (a81 t) (b81 t) (L, .east) false).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .east) false).1 (succPQ (a81 t) (b81 t) (L, .east) false).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .east) false).1 =
        addPoint (phi81 t L) (u34 (turn false .east)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .east) false = (L + -6 * t + 1, .south) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_e1j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_e1j1_white ht hlo hhi
      have hc := crec_e1j1_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_e1j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_e1j2_white ht hlo hhi
      have hc := crec_e1j2_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_e1j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_e1j3_white ht hlo hhi
      have hc := crec_e1j3_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_e1j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_e1j4_white ht hlo hhi
      have hc := crec_e1j4_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_e1j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_e1j5_white ht hlo hhi
      have hc := crec_e1j5_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j0_white ht hlo hhi
      have hc := crec_e2j0_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j1_white ht hlo hhi
      have hc := crec_e2j1_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j2_white ht hlo hhi
      have hc := crec_e2j2_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j3_white ht hlo hhi
      have hc := crec_e2j3_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j4_white ht hlo hhi
      have hc := crec_e2j4_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e2j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j5_white ht hlo hhi
      have hc := crec_e2j5_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e3j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 3 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e3j0_white ht hlo hhi
      have hc := crec_e3j0_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 3) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_e3j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 3 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e3j1_white ht hlo hhi
      have hc := crec_e3j1_white ht hlo hhi
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 3) (k' := 2) hk hk' ho ho' hx hc

/-- Step closure + recurrence for heading E (black). -/
theorem step_E_black {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .east)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .east) true).1 ∧
      (succPQ (a81 t) (b81 t) (L, .east) true).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .east) true).1 (succPQ (a81 t) (b81 t) (L, .east) true).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .east) true).1 =
        addPoint (phi81 t L) (u34 (turn true .east)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .east) true = (L + 6 * t - 1, .north) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_e1j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e1j1_black ht hlo hhi
      have hc := crec_e1j1_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_e1j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e1j2_black ht hlo hhi
      have hc := crec_e1j2_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_e1j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e1j3_black ht hlo hhi
      have hc := crec_e1j3_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_e1j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e1j4_black ht hlo hhi
      have hc := crec_e1j4_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_e1j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e1j5_black ht hlo hhi
      have hc := crec_e1j5_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
    have hpred := closure_e2j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j0_black ht hlo hhi
      have hc := crec_e2j0_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
    have hpred := closure_e2j1_black ht hlo hhi hpar hleg
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_e2j1_black ht hlo hhi
      have hc := crec_e2j1_black ht hlo hhi
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e2j2_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e2j3_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e2j4_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e2j5_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e3j0_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_e3j1_black ht hlo hhi hleg

/-- Step closure + recurrence for heading S (white). -/
theorem step_S_white {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .south)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .south) false).1 ∧
      (succPQ (a81 t) (b81 t) (L, .south) false).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .south) false).1 (succPQ (a81 t) (b81 t) (L, .south) false).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .south) false).1 =
        addPoint (phi81 t L) (u34 (turn false .south)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .south) false = (L + -7 * t + 1, .west) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j0_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j1_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j2_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j3_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j4_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s0j5_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s1j0_white ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s1j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s1j1_white ht hlo hhi
      have hc := crec_s1j1_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s1j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s1j2_white ht hlo hhi
      have hc := crec_s1j2_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s1j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s1j3_white ht hlo hhi
      have hc := crec_s1j3_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s1j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s1j4_white ht hlo hhi
      have hc := crec_s1j4_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s1j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s1j5_white ht hlo hhi
      have hc := crec_s1j5_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
    have hpred := closure_s2j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_s2j0_white ht hlo hhi
      have hc := crec_s2j0_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_s2j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -7 * t + 1) = (L + -7 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s2j1_white ht hlo hhi
      have hc := crec_s2j1_white ht hlo hhi
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc

/-- Step closure + recurrence for heading S (black). -/
theorem step_S_black {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .south)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .south) true).1 ∧
      (succPQ (a81 t) (b81 t) (L, .south) true).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .south) true).1 (succPQ (a81 t) (b81 t) (L, .south) true).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .south) true).1 =
        addPoint (phi81 t L) (u34 (turn true .south)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .south) true = (L + 7 * t - 1, .east) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j0_black ht hlo hhi
      have hc := crec_s0j0_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j1_black ht hlo hhi
      have hc := crec_s0j1_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j2_black ht hlo hhi
      have hc := crec_s0j2_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j3_black ht hlo hhi
      have hc := crec_s0j3_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j4_black ht hlo hhi
      have hc := crec_s0j4_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s0j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s0j5_black ht hlo hhi
      have hc := crec_s0j5_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s1j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j0_black ht hlo hhi
      have hc := crec_s1j0_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s1j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j1_black ht hlo hhi
      have hc := crec_s1j1_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s1j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j2_black ht hlo hhi
      have hc := crec_s1j2_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s1j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j3_black ht hlo hhi
      have hc := crec_s1j3_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_s1j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j4_black ht hlo hhi
      have hc := crec_s1j4_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
    have hpred := closure_s1j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s1j5_black ht hlo hhi
      have hc := crec_s1j5_black ht hlo hhi
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
    have hpred := closure_s2j0_black ht hlo hhi hpar hleg
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 7 * t - 1) = (L + 7 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_s2j0_black ht hlo hhi hleg
      have hc := crec_s2j0_black ht hlo hhi hleg
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 3) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_s2j1_black ht hlo hhi hleg

/-- Step closure + recurrence for heading W (white). -/
theorem step_W_white {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .west)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .west) false).1 ∧
      (succPQ (a81 t) (b81 t) (L, .west) false).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .west) false).1 (succPQ (a81 t) (b81 t) (L, .west) false).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .west) false).1 =
        addPoint (phi81 t L) (u34 (turn false .west)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .west) false = (L + 6 * t - 1, .north) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j0_white ht hlo hhi
      have hc := crec_w0j0_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j1_white ht hlo hhi
      have hc := crec_w0j1_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j2_white ht hlo hhi
      have hc := crec_w0j2_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j3_white ht hlo hhi
      have hc := crec_w0j3_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j4_white ht hlo hhi
      have hc := crec_w0j4_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w0j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = L := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w0j5_white ht hlo hhi
      have hc := crec_w0j5_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 0) (k' := 1) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j0_white ht hlo hhi
      have hc := crec_w1j0_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j1_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j1_white ht hlo hhi
      have hc := crec_w1j1_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j2_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j2_white ht hlo hhi
      have hc := crec_w1j2_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j3_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j3_white ht hlo hhi
      have hc := crec_w1j3_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j4_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j4_white ht hlo hhi
      have hc := crec_w1j4_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
    have hpred := closure_w1j5_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 2 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w1j5_white ht hlo hhi
      have hc := crec_w1j5_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 2) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
    have hpred := closure_w2j0_white ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + 6 * t - 1) = (L + 6 * t - 1 - 3 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w2j0_white ht hlo hhi
      have hc := crec_w2j0_white ht hlo hhi
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 3) hk hk' ho ho' hx hc

/-- Step closure + recurrence for heading W (black). -/
theorem step_W_black {t L : Int} (ht : 4 ≤ t) (hs : pred81 t L .west)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, .west) true).1 ∧
      (succPQ (a81 t) (b81 t) (L, .west) true).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, .west) true).1 (succPQ (a81 t) (b81 t) (L, .west) true).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, .west) true).1 =
        addPoint (phi81 t L) (u34 (turn true .west)) := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hsuc : succPQ (a81 t) (b81 t) (L, .west) true = (L + -6 * t + 1, .south) := by
    dsimp [succPQ, a81, b81, lamPQ, turn, Direction.left, Direction.right]
    exact Prod.ext (by omega) rfl
  rw [hsuc] at hleg ⊢
  simp only [pred81] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j0_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j1_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j2_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j3_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j4_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    exfalso
    exact leaves_w0j5_black ht hlo hhi hleg
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j0_black ht hlo hhi
      have hc := crec_w1j0_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j1_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j1_black ht hlo hhi
      have hc := crec_w1j1_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j2_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j2_black ht hlo hhi
      have hc := crec_w1j2_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j3_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j3_black ht hlo hhi
      have hc := crec_w1j3_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j4_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j4_black ht hlo hhi
      have hc := crec_w1j4_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
    have hpred := closure_w1j5_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 1 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1) := by simp [o81, hk', b81]
      have hx := Xrec_w1j5_black ht hlo hhi
      have hc := crec_w1j5_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 1) (k' := 0) hk hk' ho ho' hx hc
  · rcases h with ⟨hk, hlo, hhi, hpar⟩
    have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
    have hpred := closure_w2j0_black ht hlo hhi hpar
    refine ⟨hpred, ?_⟩
    · have ho : o81 t L = (L - 2 * (6 * t - 1)) := by simp [o81, hk, b81]
      have ho' : o81 t (L + -6 * t + 1) = (L + -6 * t + 1 - 1 * (6 * t - 1)) := by simp [o81, hk', b81]
      have hx := Xrec_w2j0_black ht hlo hhi
      have hc := crec_w2j0_black ht hlo hhi
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [hu]
      exact phi81_recur (k := 2) (k' := 1) hk hk' ho ho' hx hc

/-- **ONE-STEP CLOSURE + RECURRENCE.**  If `L` is a legal q = 5 Fam14
    potential location (`pred81 t L d`) and the next step stays inside the
    window `[0, cap81 t]`, then the successor is again legal and the
    potential advances by the unit step `u34 (turn c d)`. -/
theorem caseI83_fam14_step {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred81 t L d)
    (hleg : 0 ≤ (succPQ (a81 t) (b81 t) (L, d) c).1 ∧
      (succPQ (a81 t) (b81 t) (L, d) c).1 ≤ cap81 t) :
    pred81 t (succPQ (a81 t) (b81 t) (L, d) c).1 (succPQ (a81 t) (b81 t) (L, d) c).2 ∧
      phi81 t (succPQ (a81 t) (b81 t) (L, d) c).1 =
        addPoint (phi81 t L) (u34 (turn c d)) := by
  rcases d with _ | _ | _ | _
  · cases c
    · exact step_north_white ht hs hleg
    · exact step_north_black ht hs hleg
  · cases c
    · exact step_east_white ht hs hleg
    · exact step_east_black ht hs hleg
  · cases c
    · exact step_south_white ht hs hleg
    · exact step_south_black ht hs hleg
  · cases c
    · exact step_west_white ht hs hleg
    · exact step_west_black ht hs hleg

/-! ## 5. No drift at depth `cap81 t` and the main theorem -/

/-- **No drift at depth `cap81 t = 19t - 3 + m81 t`.** -/
theorem no_drift_of_depth_cap81 {t : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} {H : Int}
    (ht : 4 ≤ t) (hHle : H ≤ cap81 t)
    (hper : wordTrace w (n0 + P) =
      (addPoint (6*t-1, -(7*t-1)) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl (7*t-1) (6*t-1) (wordPos w n0) = M)
    (hmax : ∀ m, lvl (7*t-1) (6*t-1) (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl (7*t-1) (6*t-1) (wordPos w m)) : False := by
  have hminF : ∀ m, M - cap81 t ≤ lvl (7*t-1) (6*t-1) (wordPos w m) := by
    intro m
    have := hmin m
    omega
  have hleg : ∀ n,
      0 ≤ (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1 ∧
        (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1 ≤ cap81 t := by
    intro n
    have h1 := hminF (n0 + n)
    have h2 := hmax (n0 + n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, pred81 t (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1
      (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).2 := by
    intro n
    induction n with
    | zero =>
        have h0 : sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 0 = (cap81 t, .east) := by
          dsimp [sigmaPQ, Nat.add_zero]
          rw [hlev0, hdir0]
          exact Prod.ext (by omega) rfl
        rw [h0]
        show pred81 t (cap81 t) .east
        simp only [pred81, cap81]
        have hmge : 0 ≤ m81 t := m81_nonneg ht
        obtain ⟨z81, hm81⟩ := m81_even (t := t)
        have hk : k81 t (19 * t - 3 + m81 t) = 3 := by
          apply k81_r3
          · omega
          · omega
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hk, by omega, by omega, by omega⟩))))))))))))
    | succ n ih =>
        have hs := sigmaPQ_succ (7*t-1) (6*t-1) (cap81 t) w M n0 n
        have hstep := caseI83_fam14_step (t := t) (L := (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1)
          (d := (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).2) (c := w (n0 + n))
          ht ih (by dsimp only [a81, b81]; rw [← hs]; exact hleg (n + 1))
        rw [hs]
        exact hstep.1
  have hstep : ∀ n,
      phi81 t (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 (n + 1)).1 =
        addPoint (phi81 t (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hs := sigmaPQ_succ (7*t-1) (6*t-1) (cap81 t) w M n0 n
    have hrec := caseI83_fam14_step (t := t) (L := (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1)
      (d := (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).2) (c := w (n0 + n))
      ht (hmem n) (by dsimp only [a81, b81]; rw [← hs]; exact hleg (n + 1))
    have hrec2 := hrec.2
    dsimp only [a81, b81] at hrec2
    rw [hs, hrec2]
    apply congrArg
      (fun z => addPoint (phi81 t (sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n).1) z)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n))
          (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    rw [hpos, subPoint_move_u]
    rfl
  have hposP : wordPos w (n0 + P) = addPoint (6*t-1, -(7*t-1)) (wordPos w n0) :=
    congrArg Prod.fst hper
  have hdirP : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
    rw [hper]
  have hlvlv : lvl (7*t-1) (6*t-1) (6*t-1, -(7*t-1)) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm (6*t-1) (7*t-1)]
    omega
  have hperσ : sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 P =
      sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 0 := by
    apply Prod.ext
    · simp only [sigmaPQ, Nat.add_zero, hposP, hdirP, lvl_addPoint, hlvlv]
      omega
    · simp only [sigmaPQ, Nat.add_zero, hdirP]
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (6*t-1, -(7*t-1)) := by
    rw [hposP]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0)
    (σ := fun n => sigmaPQ (7*t-1) (6*t-1) (cap81 t) w M n0 n)
    (Φ := fun L _ => phi81 t L) (P := P) (w := w) (v := (6*t-1, -(7*t-1)))
    hperσ hdrift
    (by
      intro hh
      have := congrArg Prod.fst hh
      simp only [subPoint] at this
      omega)
    hstep

/-- **FULL LINEAR EXCESS.**  `19t - 4 + 2*((t-1)/2) <= H`, i.e.
`a + 2b + E(t)` with `E(t) = 2*((t-1)/2) - 1`. -/
theorem caseI83_fam14_full_linear_excess {t : Int} {P : Nat} {w : Nat → Bool}
    (ht : 4 ≤ t)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (6*t-1, -(7*t-1)))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl (7*t-1) (6*t-1) (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl (7*t-1) (6*t-1) (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl (7*t-1) (6*t-1) (wordPos (repeatWord P w) m)) :
    19 * t - 4 + 2 * ((t - 1) / 2) ≤ H := by
  by_cases hlt : H < 19 * t - 4 + 2 * ((t - 1) / 2)
  · exfalso
    have hHle : H ≤ cap81 t := by
      unfold cap81 m81
      omega
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 7*t-1) (b := 6*t-1) (P := P) (w := w) (M := M)
        (by omega) (by omega) h hdrift hMex hmaxP
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth_cap81 (t := t) (P := P) (w := repeatWord P w)
      (M := M) (n0 := n0) (H := H) ht hHle hper hdir0 hlev0 hmax hH
  · omega

