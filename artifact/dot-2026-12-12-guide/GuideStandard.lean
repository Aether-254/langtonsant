import GuideRetain

/-!
# Reading the standardness bit from the temporal signature

The period classification enters only via a single implication.
Both bounds below refer to ordinary changes, not just changes
between two nonempty estimates.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0
variable {r : Check} {f : FiniteState} {a : Pair}

def PeriodRule := ∀ {s : State} {t : Nat} {v : Point},
  FiniteSupport s.board → HighwayFrom s t 104 v → EventuallyStandard s

def tag : Option Pair → Bool
  | none => false
  | some p => p.2==104

def accepts (r : Check) (xs : List Bool) := tag (observe r xs)

theorem standard_bit (p : PeriodRule) {y : Option Pair} (a : Correct f.toState y) :
    tag y=true ↔ EventuallyStandard f.toState := by
  cases y with
  | none =>
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨t,v,_,h⟩
    exact (a ⟨(t,104),show 0<104 from by decide,v,h.1⟩).elim
  | some b =>
    change Earliest f.toState b at a
    simp only [tag,beq_iff_eq]
    refine ⟨?_,standard_min a⟩
    intro t
    obtain ⟨v,h⟩ := a.1.2
    rw [t] at h
    exact p f.finiteSupport h

theorem standard_limit (p : PeriodRule) (e : Accurate r) (f : FiniteState) :
    ∃ n, ∀ k≥n, (accepts r (tape f.toState k)=true ↔ EventuallyStandard f.toState) := by
  obtain ⟨y,a,n,h⟩ := limit (r:=r) e reduced f
  refine ⟨n,?_⟩
  intro k l
  change tag (view r f k)=true ↔ _
  rw [h k l]
  exact standard_bit p a

theorem standard_cap (e : Accurate r) (f : FiniteState) (n : Nat) :
    changes (fun i => accepts r (tape f.toState i)) n≤2*f.black.length+1 :=
  Nat.le_trans (postprocess (view r f) tag n) (cap e reduced f n)

theorem positive_rule (e : Accurate r) (h : Guide.Exists f.toState) :
    ∃ a, Earliest f.toState a ∧ Settles (kept r f) a := by
  obtain ⟨a,b⟩ := reduced f.toState h
  exact ⟨a,b,retain_limit e b⟩

#print axioms standard_bit
#print axioms standard_limit
#print axioms standard_cap
#print axioms positive_rule
end LangtonsAnt.Pigment.Guide
