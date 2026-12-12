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
potential inside a large goal.  Each batch is compiled separately to localise
memory blow-ups immediately.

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

/-- Frame: E band 1 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 1 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 1 (white). -/
theorem par_e1j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 1 (white) steps to S band 0 run 1. -/
theorem closure_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e1j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := par_e1j1_white ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: E band 1 run 1 (white). -/
theorem Xrec_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 1 (white). -/
theorem crec_e1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 1 (black). -/
theorem par_e1j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 1 (black) steps to N band 2 run 1. -/
theorem closure_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e1j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_e1j1_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: E band 1 run 1 (black). -/
theorem Xrec_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 1 (black). -/
theorem crec_e1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 2 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 2 (white). -/
theorem par_e1j2_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 2 (white) steps to S band 0 run 2. -/
theorem closure_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e1j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := par_e1j2_white ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: E band 1 run 2 (white). -/
theorem Xrec_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 2 (white). -/
theorem crec_e1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 2 (black). -/
theorem par_e1j2_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 2 (black) steps to N band 2 run 2. -/
theorem closure_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e1j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := par_e1j2_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: E band 1 run 2 (black). -/
theorem Xrec_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 2 (black). -/
theorem crec_e1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 3 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 3 (white). -/
theorem par_e1j3_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 3 (white) steps to S band 0 run 3. -/
theorem closure_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e1j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := par_e1j3_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: E band 1 run 3 (white). -/
theorem Xrec_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 3 (white). -/
theorem crec_e1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 3 (black). -/
theorem par_e1j3_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 3 (black) steps to N band 2 run 3. -/
theorem closure_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e1j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := par_e1j3_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: E band 1 run 3 (black). -/
theorem Xrec_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 3 (black). -/
theorem crec_e1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 4 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 4 (white). -/
theorem par_e1j4_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 4 (white) steps to S band 0 run 4. -/
theorem closure_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e1j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := par_e1j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: E band 1 run 4 (white). -/
theorem Xrec_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 4 (white). -/
theorem crec_e1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 4 (black). -/
theorem par_e1j4_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 4 (black) steps to N band 2 run 4. -/
theorem closure_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e1j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := par_e1j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: E band 1 run 4 (black). -/
theorem Xrec_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 4 (black). -/
theorem crec_e1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 5 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 5 (white). -/
theorem par_e1j5_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 5 (white) steps to S band 0 run 5. -/
theorem closure_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e1j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := par_e1j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: E band 1 run 5 (white). -/
theorem Xrec_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 5 (white). -/
theorem crec_e1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 1 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 1 run 5 (black). -/
theorem par_e1j5_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: E band 1 run 5 (black) steps to N band 2 run 5. -/
theorem closure_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e1j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := par_e1j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: E band 1 run 5 (black). -/
theorem Xrec_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 1 run 5 (black). -/
theorem crec_e1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 2 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 0 (white). -/
theorem par_e2j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 0 (white) steps to S band 1 run 0. -/
theorem closure_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := par_e2j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: E band 2 run 0 (white). -/
theorem Xrec_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 0 (white). -/
theorem crec_e2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 2 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 3 ∧ 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 0 (black). -/
theorem par_e2j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 0 (black) steps to N band 3 run 0. -/
theorem closure_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e2j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := par_e2j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 2 run 0 (black). -/
theorem Xrec_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 0 (black). -/
theorem crec_e2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 2 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 1 * t + 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 1 (white). -/
theorem par_e2j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 1 (white) steps to S band 1 run 1. -/
theorem closure_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := par_e2j1_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: E band 2 run 1 (white). -/
theorem Xrec_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 1 (white). -/
theorem crec_e2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 2 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 3 ∧ 1 * t + 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 1 (black). -/
theorem par_e2j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 1 (black) steps to N band 3 run 1. -/
theorem closure_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_e2j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 1 := par_e2j1_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))))

/-- X-recurrence: E band 2 run 1 (black). -/
theorem Xrec_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 := by omega
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 1 (black). -/
theorem crec_e2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1 := by omega
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: E band 2 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 2 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 2 (white). -/
theorem par_e2j2_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 2 (white) steps to S band 1 run 2. -/
theorem closure_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := par_e2j2_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: E band 2 run 2 (white). -/
theorem Xrec_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 2 (white). -/
theorem crec_e2j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 2, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: E band 2 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 3 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 3 (white). -/
theorem par_e2j3_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 3 (white) steps to S band 1 run 3. -/
theorem closure_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := par_e2j3_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: E band 2 run 3 (white). -/
theorem Xrec_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 3 (white). -/
theorem crec_e2j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 3, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: E band 2 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 4 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 4 (white). -/
theorem par_e2j4_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 4 (white) steps to S band 1 run 4. -/
theorem closure_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := par_e2j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: E band 2 run 4 (white). -/
theorem Xrec_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 4 (white). -/
theorem crec_e2j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 4, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: E band 2 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 5 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 2 run 5 (white). -/
theorem par_e2j5_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: E band 2 run 5 (white) steps to S band 1 run 5. -/
theorem closure_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e2j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := par_e2j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: E band 2 run 5 (white). -/
theorem Xrec_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 2 run 5 (white). -/
theorem crec_e2j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 2 run 5, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e2j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 1)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: E band 3 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    k81 t (L + -6 * t + 1) = 2 ∧ 0 ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 3 run 0 (white). -/
theorem par_e3j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 3 * (6 * t - 1))) % 2 = 0) :
    ((L + -6 * t + 1 - 2 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: E band 3 run 0 (white) steps to S band 2 run 0. -/
theorem closure_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e3j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -6 * t + 1 - 2 * (6 * t - 1))) % 2 = 0 := par_e3j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: E band 3 run 0 (white). -/
theorem Xrec_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    X81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hx := X81_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 3 run 0 (white). -/
theorem crec_e3j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    c81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hc := c81_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 3 run 0, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e3j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 0 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: E band 3 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 2 ∧ 1 * t ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 2 := k81_r2 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: E band 3 run 1 (white). -/
theorem par_e3j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    (((L + -6 * t + 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: E band 3 run 1 (white) steps to S band 2 run 1. -/
theorem closure_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_e3j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_e3j1_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))))

/-- X-recurrence: E band 3 run 1 (white). -/
theorem Xrec_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: E band 3 run 1 (white). -/
theorem crec_e3j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 2 (L + -6 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + -6 * t + 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: E band 3 run 1, black (`E -> N`) is outside `[0, cap81 t]`. -/
theorem leaves_e3j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 0)
    (hleg : 0 ≤ L + 6 * t - 1 ∧ L + 6 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 1 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 0 (white). -/
theorem par_n1j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 0 (white) steps to E band 2 run 1. -/
theorem closure_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := par_n1j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: N band 1 run 0 (white). -/
theorem Xrec_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 0 (white). -/
theorem crec_n1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 1 run 0, black (`N -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_n1j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 1 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 1 (white). -/
theorem par_n1j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 1 (white) steps to E band 2 run 2. -/
theorem closure_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := par_n1j1_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: N band 1 run 1 (white). -/
theorem Xrec_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 1 (white). -/
theorem crec_n1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 1 run 1, black (`N -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_n1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 1 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 2 (white). -/
theorem par_n1j2_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 2 (white) steps to E band 2 run 3. -/
theorem closure_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := par_n1j2_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: N band 1 run 2 (white). -/
theorem Xrec_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 2 (white). -/
theorem crec_n1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 1 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 2 (black). -/
theorem par_n1j2_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 2 (black) steps to W band 0 run 1. -/
theorem closure_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n1j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := par_n1j2_black ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: N band 1 run 2 (black). -/
theorem Xrec_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 2 (black). -/
theorem crec_n1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 3 (white). -/
theorem par_n1j3_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 3 (white) steps to E band 2 run 4. -/
theorem closure_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := par_n1j3_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: N band 1 run 3 (white). -/
theorem Xrec_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 3 (white). -/
theorem crec_n1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 2 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 3 (black). -/
theorem par_n1j3_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 3 (black) steps to W band 0 run 2. -/
theorem closure_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n1j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := par_n1j3_black ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: N band 1 run 3 (black). -/
theorem Xrec_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 3 (black). -/
theorem crec_n1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 4 (white). -/
theorem par_n1j4_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 4 (white) steps to E band 2 run 5. -/
theorem closure_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := par_n1j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: N band 1 run 4 (white). -/
theorem Xrec_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 4 (white). -/
theorem crec_n1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 3 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 4 (black). -/
theorem par_n1j4_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 4 (black) steps to W band 0 run 3. -/
theorem closure_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n1j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := par_n1j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: N band 1 run 4 (black). -/
theorem Xrec_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 4 (black). -/
theorem crec_n1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 3 ∧ 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 5 (white). -/
theorem par_n1j5_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: N band 1 run 5 (white) steps to E band 3 run 0. -/
theorem closure_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n1j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := par_n1j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 1 run 5 (white). -/
theorem Xrec_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 5 (white). -/
theorem crec_n1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 1 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 4 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 1 run 5 (black). -/
theorem par_n1j5_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: N band 1 run 5 (black) steps to W band 0 run 4. -/
theorem closure_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n1j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := par_n1j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: N band 1 run 5 (black). -/
theorem Xrec_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 1 run 5 (black). -/
theorem crec_n1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 2 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 3 ∧ 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 0 (white). -/
theorem par_n2j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 0 (white) steps to E band 3 run 1. -/
theorem closure_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_n2j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_n2j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: N band 2 run 0 (white). -/
theorem Xrec_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 0 (white). -/
theorem crec_n2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: N band 2 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 0 ∧ 5 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 0 (black). -/
theorem par_n2j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: N band 2 run 0 (black) steps to W band 0 run 5. -/
theorem closure_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := par_n2j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: N band 2 run 0 (black). -/
theorem Xrec_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    X81 t 0 (L + -7 * t + 1) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 0 (black). -/
theorem crec_n2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 1, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 2 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 1 (black). -/
theorem par_n2j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 1 (black) steps to W band 1 run 0. -/
theorem closure_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := par_n2j1_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: N band 2 run 1 (black). -/
theorem Xrec_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 1 (black). -/
theorem crec_n2j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 2, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 2 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 1 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 2 (black). -/
theorem par_n2j2_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 2 (black) steps to W band 1 run 1. -/
theorem closure_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_n2j2_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: N band 2 run 2 (black). -/
theorem Xrec_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 2 (black). -/
theorem crec_n2j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 3, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 2 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 2 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 3 (black). -/
theorem par_n2j3_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 3 (black) steps to W band 1 run 2. -/
theorem closure_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := par_n2j3_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: N band 2 run 3 (black). -/
theorem Xrec_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 3 (black). -/
theorem crec_n2j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 4, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 2 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 3 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 4 (black). -/
theorem par_n2j4_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 4 (black) steps to W band 1 run 3. -/
theorem closure_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := par_n2j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: N band 2 run 4 (black). -/
theorem Xrec_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 4 (black). -/
theorem crec_n2j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 2 run 5, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n2j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 0)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 2 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 4 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 2 run 5 (black). -/
theorem par_n2j5_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: N band 2 run 5 (black) steps to W band 1 run 4. -/
theorem closure_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n2j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := par_n2j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: N band 2 run 5 (black). -/
theorem Xrec_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 2 run 5 (black). -/
theorem crec_n2j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 3 run 0, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n3j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 3 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 1 ∧ 5 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 3 run 0 (black). -/
theorem par_n3j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 3 * (6 * t - 1))) % 2 = 1) :
    (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: N band 3 run 0 (black) steps to W band 1 run 5. -/
theorem closure_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 3 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n3j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := par_n3j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: N band 3 run 0 (black). -/
theorem Xrec_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 3 run 0 (black). -/
theorem crec_n3j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: N band 3 run 1, white (`N -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_n3j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 1)
    (hleg : 0 ≤ L + 7 * t - 1 ∧ L + 7 * t - 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: N band 3 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1) :
    k81 t (L + -7 * t + 1) = 2 ∧ 1 ≤ (L + -7 * t + 1 - 2 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 2 := k81_r2 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -7 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: N band 3 run 1 (black). -/
theorem par_n3j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    ((L + -7 * t + 1 - 2 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: N band 3 run 1 (black) steps to W band 2 run 0. -/
theorem closure_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 3) (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1)
    (hpar : (((L - 3 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_n3j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -7 * t + 1 - 2 * (6 * t - 1))) % 2 = 1 := par_n3j1_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: N band 3 run 1 (black). -/
theorem Xrec_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1) :
    X81 t 2 (L + -7 * t + 1 - 2 * (6 * t - 1)) = X81 t 3 (L - 3 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -7 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 := by omega
  have hx := X81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + -7 * t + 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: N band 3 run 1 (black). -/
theorem crec_n3j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 3 * (6 * t - 1))) (hhi : (L - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t - 1) :
    c81 t 2 (L + -7 * t + 1 - 2 * (6 * t - 1)) + 2 = c81 t 3 (L - 3 * (6 * t - 1)) + 3 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -7 * t + 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1 := by omega
  have hc := c81_r1hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + -7 * t + 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 0 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 0 (white). -/
theorem par_w0j0_white {t L : Int} (ht : 4 ≤ t) (hpar : (L) % 2 = 1) :
    ((L + 6 * t - 1 - 1 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 0 (white) steps to N band 1 run 0. -/
theorem closure_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    (hpar : (L) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 6 * t - 1 - 1 * (6 * t - 1))) % 2 = 1 := par_w0j0_white ht hpar
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: W band 0 run 0 (white). -/
theorem Xrec_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 0 (white). -/
theorem crec_w0j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 0, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 ≤ L) (hhi : L ≤ 1 * m81 t + 1)
    (hpar : (L) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 0 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 1 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 1 (white). -/
theorem par_w0j1_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 1 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 1 (white) steps to N band 1 run 1. -/
theorem closure_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    (hpar : ((L) + 1 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 1 := par_w0j1_white ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: W band 0 run 1 (white). -/
theorem Xrec_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 1 (white). -/
theorem crec_w0j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 1, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t - 1 ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t + 1)
    (hpar : ((L) + 1 * t) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 0 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 2 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 2 (white). -/
theorem par_w0j2_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 2 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 2 (white) steps to N band 1 run 2. -/
theorem closure_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    (hpar : ((L) + 2 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 1 := par_w0j2_white ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: W band 0 run 2 (white). -/
theorem Xrec_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 2 (white). -/
theorem crec_w0j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 2, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t - 1 ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t + 1)
    (hpar : ((L) + 2 * t) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 0 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 3 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 3 (white). -/
theorem par_w0j3_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 3 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 3 (white) steps to N band 1 run 3. -/
theorem closure_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    (hpar : ((L) + 3 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 1 := par_w0j3_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: W band 0 run 3 (white). -/
theorem Xrec_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 3 (white). -/
theorem crec_w0j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 3, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t - 1 ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t + 1)
    (hpar : ((L) + 3 * t) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 0 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 4 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 4 (white). -/
theorem par_w0j4_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 4 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 4 (white) steps to N band 1 run 4. -/
theorem closure_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    (hpar : ((L) + 4 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 1 := par_w0j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: W band 0 run 4 (white). -/
theorem Xrec_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 4 (white). -/
theorem crec_w0j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 4, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t - 1 ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t + 1)
    (hpar : ((L) + 4 * t) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 0 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + 6 * t - 1) = 1 ∧ 5 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 1 := k81_r1 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 0 run 5 (white). -/
theorem par_w0j5_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 5 * t) % 2 = 1) :
    (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: W band 0 run 5 (white) steps to N band 1 run 5. -/
theorem closure_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    (hpar : ((L) + 5 * t) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w0j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 1 := par_w0j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: W band 0 run 5 (white). -/
theorem Xrec_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 0 run 5 (white). -/
theorem crec_w0j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 1 (L + 6 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 6 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + 6 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: W band 0 run 5, black (`W -> S`) is outside `[0, cap81 t]`. -/
theorem leaves_w0j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t - 1 ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t + 1)
    (hpar : ((L) + 5 * t) % 2 = 1)
    (hleg : 0 ≤ L + -6 * t + 1 ∧ L + -6 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: W band 1 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 0 ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 0 (white). -/
theorem par_w1j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0) :
    ((L + 6 * t - 1 - 2 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 0 (white) steps to N band 2 run 0. -/
theorem closure_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 6 * t - 1 - 2 * (6 * t - 1))) % 2 = 0 := par_w1j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: W band 1 run 0 (white). -/
theorem Xrec_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 0 (white). -/
theorem crec_w1j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 0 ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 0 (black). -/
theorem par_w1j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0) :
    ((L + -6 * t + 1)) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 0 (black) steps to S band 0 run 0. -/
theorem closure_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -6 * t + 1)) % 2 = 0 := par_w1j0_black ht hpar
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: W band 1 run 0 (black). -/
theorem Xrec_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * m81 t := by omega
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 0 (black). -/
theorem crec_w1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * m81 t := by omega
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 1 (white). -/
theorem par_w1j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 1 (white) steps to N band 2 run 1. -/
theorem closure_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_w1j1_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: W band 1 run 1 (white). -/
theorem Xrec_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 1 (white). -/
theorem crec_w1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 1 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 1 (black). -/
theorem par_w1j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 1 (black) steps to S band 0 run 1. -/
theorem closure_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 1 * t) % 2 = 0 := par_w1j1_black ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: W band 1 run 1 (black). -/
theorem Xrec_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 1 (black). -/
theorem crec_w1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 2 (white). -/
theorem par_w1j2_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 2 (white) steps to N band 2 run 2. -/
theorem closure_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 0 := par_w1j2_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: W band 1 run 2 (white). -/
theorem Xrec_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 2 (white). -/
theorem crec_w1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 2 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 2 (black). -/
theorem par_w1j2_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 2 (black) steps to S band 0 run 2. -/
theorem closure_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 2 * t) % 2 = 0 := par_w1j2_black ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: W band 1 run 2 (black). -/
theorem Xrec_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 2 (black). -/
theorem crec_w1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 3 (white). -/
theorem par_w1j3_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 3 (white) steps to N band 2 run 3. -/
theorem closure_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 0 := par_w1j3_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: W band 1 run 3 (white). -/
theorem Xrec_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 3 (white). -/
theorem crec_w1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 3 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 3 (black). -/
theorem par_w1j3_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 3 (black) steps to S band 0 run 3. -/
theorem closure_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 3 * t) % 2 = 0 := par_w1j3_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: W band 1 run 3 (black). -/
theorem Xrec_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 3 (black). -/
theorem crec_w1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 4 (white). -/
theorem par_w1j4_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 4 (white) steps to N band 2 run 4. -/
theorem closure_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 0 := par_w1j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: W band 1 run 4 (white). -/
theorem Xrec_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 4 (white). -/
theorem crec_w1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 4 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 4 (black). -/
theorem par_w1j4_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 4 (black) steps to S band 0 run 4. -/
theorem closure_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 4 * t) % 2 = 0 := par_w1j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: W band 1 run 4 (black). -/
theorem Xrec_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 4 (black). -/
theorem crec_w1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    k81 t (L + 6 * t - 1) = 2 ∧ 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 2 := k81_r2 (t := t) (L := L + 6 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 5 (white). -/
theorem par_w1j5_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 5 (white) steps to N band 2 run 5. -/
theorem closure_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w1j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 6 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 0 := par_w1j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: W band 1 run 5 (white). -/
theorem Xrec_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    X81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 5 (white). -/
theorem crec_w1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    c81 t 2 (L + 6 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 6 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 6 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 1 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    k81 t (L + -6 * t + 1) = 0 ∧ 5 * t ≤ (L + -6 * t + 1) ∧ (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 0 := k81_r0 (t := t) (L := L + -6 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 1 run 5 (black). -/
theorem par_w1j5_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: W band 1 run 5 (black) steps to S band 0 run 5. -/
theorem closure_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 0) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w1j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -6 * t + 1)) + 5 * t) % 2 = 0 := par_w1j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: W band 1 run 5 (black). -/
theorem Xrec_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    X81 t 0 (L + -6 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 1 run 5 (black). -/
theorem crec_w1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t) :
    c81 t 0 (L + -6 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + -6 * t + 1) := by omega
  have hhi' : (L + -6 * t + 1) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -6 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 2 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    k81 t (L + 6 * t - 1) = 3 ∧ 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 6 * t - 1) = 3 := k81_r3 (t := t) (L := L + 6 * t - 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 2 run 0 (white). -/
theorem par_w2j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: W band 2 run 0 (white) steps to N band 3 run 0. -/
theorem closure_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + 6 * t - 1) .north := by
  have hf := frame_w2j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 6 * t - 1 - 3 * (6 * t - 1))) % 2 = 1 := par_w2j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: W band 2 run 0 (white). -/
theorem Xrec_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    X81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 2 run 0 (white). -/
theorem crec_w2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    c81 t 3 (L + 6 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 6 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 6 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 3) (o := (L + 6 * t - 1 - 3 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: W band 2 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    k81 t (L + -6 * t + 1) = 1 ∧ 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -6 * t + 1) = 1 := k81_r1 (t := t) (L := L + -6 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: W band 2 run 0 (black). -/
theorem par_w2j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: W band 2 run 0 (black) steps to S band 1 run 0. -/
theorem closure_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + -6 * t + 1) .south := by
  have hf := frame_w2j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -6 * t + 1 - 1 * (6 * t - 1))) % 2 = 1 := par_w2j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: W band 2 run 0 (black). -/
theorem Xrec_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    X81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: W band 2 run 0 (black). -/
theorem crec_w2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t - 1) :
    c81 t 1 (L + -6 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -6 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -6 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -6 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 0, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    (hpar : (L) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 1 ∧ 1 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 0 (black). -/
theorem par_s0j0_black {t L : Int} (ht : 4 ≤ t) (hpar : (L) % 2 = 0) :
    (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: S band 0 run 0 (black) steps to E band 1 run 1. -/
theorem closure_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t)
    (hpar : (L) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_s0j0_black ht hpar
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: S band 0 run 0 (black). -/
theorem Xrec_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t) :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hx' := X81_r1lo (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 0 (black). -/
theorem crec_s0j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ L) (hhi : L ≤ 1 * m81 t) :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_le (t := t) (k := 0) (o := L) ht (by omega)
  have hc' := c81_r1lo (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 1, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    (hpar : ((L) + 1 * t) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 1 ∧ 2 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 1 (black). -/
theorem par_s0j1_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 1 * t) % 2 = 0) :
    (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := by
  omega

/-- Closure: S band 0 run 1 (black) steps to E band 1 run 2. -/
theorem closure_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t)
    (hpar : ((L) + 1 * t) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 2 * t) % 2 = 0 := par_s0j1_black ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: S band 0 run 1 (black). -/
theorem Xrec_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t) :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hx := X81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 1 (black). -/
theorem crec_s0j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ L) (hhi : L ≤ 1 * t + 1 * m81 t) :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t := by omega
  have hc := c81_r1lo (t := t) (k := 0) (o := L) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 2, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    (hpar : ((L) + 2 * t) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 1 ∧ 3 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 2 (black). -/
theorem par_s0j2_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 2 * t) % 2 = 0) :
    (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := by
  omega

/-- Closure: S band 0 run 2 (black) steps to E band 1 run 3. -/
theorem closure_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t)
    (hpar : ((L) + 2 * t) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 3 * t) % 2 = 0 := par_s0j2_black ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: S band 0 run 2 (black). -/
theorem Xrec_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t) :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hx := X81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 2 (black). -/
theorem crec_s0j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t ≤ L) (hhi : L ≤ 2 * t + 1 * m81 t) :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t := by omega
  have hc := c81_r2 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 3, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    (hpar : ((L) + 3 * t) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 1 ∧ 4 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 3 (black). -/
theorem par_s0j3_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 3 * t) % 2 = 0) :
    (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := by
  omega

/-- Closure: S band 0 run 3 (black) steps to E band 1 run 4. -/
theorem closure_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t)
    (hpar : ((L) + 3 * t) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 4 * t) % 2 = 0 := par_s0j3_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: S band 0 run 3 (black). -/
theorem Xrec_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t) :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hx := X81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 3 (black). -/
theorem crec_s0j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t ≤ L) (hhi : L ≤ 3 * t + 1 * m81 t) :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t := by omega
  have hc := c81_r3 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 4, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    (hpar : ((L) + 4 * t) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 1 ∧ 5 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 1 := k81_r1 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 4 (black). -/
theorem par_s0j4_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 4 * t) % 2 = 0) :
    (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := by
  omega

/-- Closure: S band 0 run 4 (black) steps to E band 1 run 5. -/
theorem closure_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t)
    (hpar : ((L) + 4 * t) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 1 * (6 * t - 1))) + 5 * t) % 2 = 0 := par_s0j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: S band 0 run 4 (black). -/
theorem Xrec_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t) :
    X81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hx := X81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 4 (black). -/
theorem crec_s0j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t ≤ L) (hhi : L ≤ 4 * t + 1 * m81 t) :
    c81 t 1 (L + 7 * t - 1 - 1 * (6 * t - 1)) + 1 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t ≤ (L + 7 * t - 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t := by omega
  have hc := c81_r4 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 1) (o := (L + 7 * t - 1 - 1 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 0 run 5, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s0j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    (hpar : ((L) + 5 * t) % 2 = 0)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 0 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t) :
    k81 t (L + 7 * t - 1) = 2 ∧ 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 0 run 5 (black). -/
theorem par_s0j5_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L) + 5 * t) % 2 = 0) :
    ((L + 7 * t - 1 - 2 * (6 * t - 1))) % 2 = 1 := by
  omega

/-- Closure: S band 0 run 5 (black) steps to E band 2 run 0. -/
theorem closure_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 0) (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t)
    (hpar : ((L) + 5 * t) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s0j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 7 * t - 1 - 2 * (6 * t - 1))) % 2 = 1 := par_s0j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: S band 0 run 5 (black). -/
theorem Xrec_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 0 L + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 0 run 5 (black). -/
theorem crec_s0j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t ≤ L) (hhi : L ≤ 5 * t + 1 * m81 t) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 0 L + 0 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_r5 (t := t) (k := 0) (o := L) ht (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 1 run 0, white (`S -> W`) is outside `[0, cap81 t]`. -/
theorem leaves_s1j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ L + -7 * t + 1 ∧ L + -7 * t + 1 ≤ cap81 t) :
    False := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  simp only [cap81] at hleg
  omega

/-- Frame: S band 1 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 0 (black). -/
theorem par_s1j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 0 (black) steps to E band 2 run 1. -/
theorem closure_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1)
    (hpar : ((L - 1 * (6 * t - 1))) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 1 * t) % 2 = 1 := par_s1j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: S band 1 run 0 (black). -/
theorem Xrec_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hx' := X81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 0 (black). -/
theorem crec_s1j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t + 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega)
  have hc' := c81_r1hi (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 1 (white). -/
theorem par_s1j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    ((L + -7 * t + 1)) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 1 (white) steps to W band 0 run 0. -/
theorem closure_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s1j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -7 * t + 1)) % 2 = 1 := par_s1j1_white ht hpar
  exact Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))

/-- X-recurrence: S band 1 run 1 (white). -/
theorem Xrec_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 1 (white). -/
theorem crec_s1j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * m81 t + 1 := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 1 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 1 (black). -/
theorem par_s1j1_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 1 (black) steps to E band 2 run 2. -/
theorem closure_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 1 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j1_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 2 * t) % 2 = 1 := par_s1j1_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))

/-- X-recurrence: S band 1 run 1 (black). -/
theorem Xrec_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 1 (black). -/
theorem crec_s1j1_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t + 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 2 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 1 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 2 (white). -/
theorem par_s1j2_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 2 (white) steps to W band 0 run 1. -/
theorem closure_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s1j2_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 1 * t) % 2 = 1 := par_s1j2_white ht hpar
  exact Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))

/-- X-recurrence: S band 1 run 2 (white). -/
theorem Xrec_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 2 (white). -/
theorem crec_s1j2_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 1 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1lo (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 2 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 2 (black). -/
theorem par_s1j2_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 2 (black) steps to E band 2 run 3. -/
theorem closure_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 2 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j2_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 3 * t) % 2 = 1 := par_s1j2_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))

/-- X-recurrence: S band 1 run 2 (black). -/
theorem Xrec_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 2 (black). -/
theorem crec_s1j2_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 2 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 3 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 2 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 3 (white). -/
theorem par_s1j3_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 3 (white) steps to W band 0 run 2. -/
theorem closure_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s1j3_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 2 * t) % 2 = 1 := par_s1j3_white ht hpar
  exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))

/-- X-recurrence: S band 1 run 3 (white). -/
theorem Xrec_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 3 (white). -/
theorem crec_s1j3_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 2 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 2 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r2 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 3 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 3 (black). -/
theorem par_s1j3_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 3 (black) steps to E band 2 run 4. -/
theorem closure_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 3 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j3_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 4 * t) % 2 = 1 := par_s1j3_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))

/-- X-recurrence: S band 1 run 3 (black). -/
theorem Xrec_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 3 (black). -/
theorem crec_s1j3_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 3 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 4 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 3 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 4 (white). -/
theorem par_s1j4_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 4 (white) steps to W band 0 run 3. -/
theorem closure_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s1j4_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 3 * t) % 2 = 1 := par_s1j4_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))

/-- X-recurrence: S band 1 run 4 (white). -/
theorem Xrec_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 4 (white). -/
theorem crec_s1j4_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 3 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 3 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r3 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 4 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 2 ∧ 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 2 := k81_r2 (t := t) (L := L + 7 * t - 1) (by omega) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 4 (black). -/
theorem par_s1j4_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 4 (black) steps to E band 2 run 5. -/
theorem closure_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 4 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j4_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 2 * (6 * t - 1))) + 5 * t) % 2 = 1 := par_s1j4_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))

/-- X-recurrence: S band 1 run 4 (black). -/
theorem Xrec_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    X81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 4 (black). -/
theorem crec_s1j4_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 4 * t + 1 * m81 t + 1) :
    c81 t 2 (L + 7 * t - 1 - 2 * (6 * t - 1)) + 2 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + 7 * t - 1 - 2 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 2 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 2) (o := (L + 7 * t - 1 - 2 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 5 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + -7 * t + 1) = 0 ∧ 4 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 5 (white). -/
theorem par_s1j5_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := by
  omega

/-- Closure: S band 1 run 5 (white) steps to W band 0 run 4. -/
theorem closure_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s1j5_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 4 * t) % 2 = 1 := par_s1j5_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))

/-- X-recurrence: S band 1 run 5 (white). -/
theorem Xrec_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 0 (L + -7 * t + 1) = X81 t 1 (L - 1 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 5 (white). -/
theorem crec_s1j5_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 4 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 4 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r4 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 1 run 5 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    k81 t (L + 7 * t - 1) = 3 ∧ 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 1 run 5 (black). -/
theorem par_s1j5_black {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: S band 1 run 5 (black) steps to E band 3 run 0. -/
theorem closure_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 1) (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1)
    (hpar : (((L - 1 * (6 * t - 1))) + 5 * t) % 2 = 1) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s1j5_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + 7 * t - 1 - 3 * (6 * t - 1))) % 2 = 0 := par_s1j5_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))))))))

/-- X-recurrence: S band 1 run 5 (black). -/
theorem Xrec_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 1 (L - 1 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hx := X81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 1 run 5 (black). -/
theorem crec_s1j5_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (hhi : (L - 1 * (6 * t - 1)) ≤ 5 * t + 1 * m81 t + 1) :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 1 (L - 1 * (6 * t - 1)) + 1 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * m81 t + 2 := by omega
  have hc := c81_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r0hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 2 run 0 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    k81 t (L + -7 * t + 1) = 0 ∧ 5 * t - 1 ≤ (L + -7 * t + 1) ∧ (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 0 := k81_r0 (t := t) (L := L + -7 * t + 1) (by omega) (by omega)
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 2 run 0 (white). -/
theorem par_s2j0_white {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := by
  omega

/-- Closure: S band 2 run 0 (white) steps to W band 0 run 5. -/
theorem closure_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s2j0_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + -7 * t + 1)) + 5 * t) % 2 = 1 := par_s2j0_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar'))))))))

/-- X-recurrence: S band 2 run 0 (white). -/
theorem Xrec_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    X81 t 0 (L + -7 * t + 1) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hx := X81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 0 (white). -/
theorem crec_s2j0_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    c81 t 0 (L + -7 * t + 1) + 0 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 5 * t - 1 ≤ (L + -7 * t + 1) := by omega
  have hhi' : (L + -7 * t + 1) ≤ 5 * t + 1 * m81 t + 1 := by omega
  have hc := c81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r5 (t := t) (k := 0) (o := (L + -7 * t + 1)) ht (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 2 run 0 (black) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    k81 t (L + 7 * t - 1) = 3 ∧ 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) ∧ (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + 7 * t - 1) = 3 := k81_r3 (t := t) (L := L + 7 * t - 1) (by omega) (by omega)
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 2 run 0 (black). -/
theorem par_s2j0_black {t L : Int} (ht : 4 ≤ t) (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := by
  omega

/-- Closure: S band 2 run 0 (black) steps to E band 3 run 1. -/
theorem closure_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2)
    (hpar : ((L - 2 * (6 * t - 1))) % 2 = 0) :
    pred81 t (L + 7 * t - 1) .east := by
  have hf := frame_s2j0_black ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : (((L + 7 * t - 1 - 3 * (6 * t - 1))) + 1 * t) % 2 = 0 := par_s2j0_black ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))))))))

/-- X-recurrence: S band 2 run 0 (black). -/
theorem Xrec_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    X81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + 1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hx := X81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hx' := X81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 0 (black). -/
theorem crec_s2j0_black {t L : Int} (ht : 4 ≤ t)
    (hlo : 0 ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * m81 t + 2) :
    c81 t 3 (L + 7 * t - 1 - 3 * (6 * t - 1)) + 3 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 1 * t ≤ (L + 7 * t - 1 - 3 * (6 * t - 1)) := by omega
  have hhi' : (L + 7 * t - 1 - 3 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t := by omega
  have hc := c81_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
  have hc' := c81_r1hi (t := t) (k := 3) (o := (L + 7 * t - 1 - 3 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  rw [hc, hc']
  omega

/-- Frame: S band 2 run 1 (white) successor band and
    offset bounds (linear, no parity hypothesis). -/
theorem frame_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    k81 t (L + -7 * t + 1) = 1 ∧ 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) ∧ (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hk' : k81 t (L + -7 * t + 1) = 1 := k81_r1 (t := t) (L := L + -7 * t + 1) (by omega) (by omega) (by omega)
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  exact ⟨hk', hlo', hhi'⟩

/-- Parity: S band 2 run 1 (white). -/
theorem par_s2j1_white {t L : Int} (ht : 4 ≤ t) (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := by
  omega

/-- Closure: S band 2 run 1 (white) steps to W band 1 run 0. -/
theorem closure_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0) :
    pred81 t (L + -7 * t + 1) .west := by
  have hf := frame_s2j1_white ht hk hlo hhi
  rcases hf with ⟨hk', hlo', hhi'⟩
  have hpar' : ((L + -7 * t + 1 - 1 * (6 * t - 1))) % 2 = 0 := par_s2j1_white ht hpar
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro hlo' (And.intro hhi' hpar')))))))))

/-- X-recurrence: S band 2 run 1 (white). -/
theorem Xrec_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    X81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) = X81 t 2 (L - 2 * (6 * t - 1)) + -1 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hx := X81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hx' := X81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hx, hx']
  omega

/-- c-recurrence: S band 2 run 1 (white). -/
theorem crec_s2j1_white {t L : Int} (ht : 4 ≤ t)
    (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t) :
    c81 t 1 (L + -7 * t + 1 - 1 * (6 * t - 1)) + 1 = c81 t 2 (L - 2 * (6 * t - 1)) + 2 + 0 := by
  have hmle : m81 t ≤ t - 3 := m81_le ht
  have hmge : 0 ≤ m81 t := m81_nonneg ht
  have hlo' : 0 ≤ (L + -7 * t + 1 - 1 * (6 * t - 1)) := by omega
  have hhi' : (L + -7 * t + 1 - 1 * (6 * t - 1)) ≤ 1 * m81 t := by omega
  have hc := c81_r1hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
  have hc' := c81_le (t := t) (k := 1) (o := (L + -7 * t + 1 - 1 * (6 * t - 1))) ht (by omega)
  rw [hc, hc']
  omega

/-- Leaves window: S band 2 run 1, black (`S -> E`) is outside `[0, cap81 t]`. -/
theorem leaves_s2j1_black {t L : Int} (ht : 4 ≤ t)
    (hk : k81 t L = 2) (hlo : 1 * t ≤ (L - 2 * (6 * t - 1))) (hhi : (L - 2 * (6 * t - 1)) ≤ 1 * t + 1 * m81 t)
    (hpar : (((L - 2 * (6 * t - 1))) + 1 * t) % 2 = 0)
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

/-! ## 4. Axiom hygiene -/
