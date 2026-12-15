import GuideStandard
import LedgerCheck
import Period104Verified

/-!
# Learning the earliest entrance and least positive period

All three programs consume only the observed list of colors.
Neither a numerical period bound nor a bound on the initial black
count is supplied. None is a finite stopping test.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0

theorem accurate : Accurate Ledger.fixed :=
  fun {_ _} h f => Ledger.fixed_iff h f

theorem period_rule : PeriodRule :=
  fun {_ _ _} => Period104Certified.standard_of_translation

def estimate : List Bool → Option Pair := observe Ledger.fixed
def verdict : List Bool → Bool := accepts Ledger.fixed
def promised : List Bool → Pair := retain Ledger.fixed

theorem all_inputs (f : FiniteState) :
    (∃ y, Correct f.toState y ∧ Settles (fun n => estimate (tape f.toState n)) y) ∧
    (∀ n, changes (fun k => estimate (tape f.toState k)) n ≤ 2*f.black.length+1) :=
  ⟨limit accurate reduced f,cap accurate reduced f⟩

theorem physical (f : FiniteState) (t p : Nat) :
    Settles (fun n => estimate (tape f.toState n)) (some (t,p)) ↔
      ∃ v, Oblique.Clock.Fundamental f.toState t p v :=
  (characterize accurate reduced f _).trans canonical

theorem absent (f : FiniteState) :
    Settles (fun n => estimate (tape f.toState n)) none ↔ ¬ Guide.Exists f.toState :=
  characterize accurate reduced f _

theorem standard (f : FiniteState) :
    (∃ n, ∀ k≥n, verdict (tape f.toState k)=true ↔ EventuallyStandard f.toState) ∧
    (∀ n, changes (fun k => verdict (tape f.toState k)) n ≤ 2*f.black.length+1) :=
  ⟨standard_limit period_rule accurate f,standard_cap accurate f⟩

theorem has_clock (f : FiniteState) (h : Guide.Exists f.toState) :
    (∃ a, Earliest f.toState a ∧ Settles (fun n => promised (tape f.toState n)) a) ∧
    (∀ n, changes (fun k => promised (tape f.toState k)) n ≤ f.black.length) :=
  ⟨positive_rule accurate h,retain_cap accurate f⟩

#print axioms accurate
#print axioms period_rule
#print axioms all_inputs
#print axioms physical
#print axioms absent
#print axioms standard
#print axioms has_clock
end LangtonsAnt.Pigment.Guide
