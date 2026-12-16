import SignCheckPrefix

/-!
# A terminating fixed-start affine Hamming decision

P=0 is tested directly. For P>0 the signed step and period
must pass short arithmetic checks. A successful early restart
can skip the geometric deadline. Failure at such a trial is
not decisive; the proved bound is used as a complete fallback.
-/

namespace LangtonsAnt.SignTrace.AffineCheck

def testAt (f : FiniteState) (T P : Nat) (d : Int) (trial : Nat) : Bool :=
  if P=0 then decide (d=0)
  else if 8≤d ∧ d≤P ∧ P%2=0 then
    if verify f T trial P d then true else verify f T (cut f T P) P d
  else false

def test (f : FiniteState) (T P : Nat) (d : Int) := testAt f T P d T

def required (f : FiniteState) (T P : Nat) := march f.black (f.run T) P 0

def solve (f : FiniteState) (T P : Nat) : Option Int :=
  let d := required f T P
  if test f T P d then some d else none

variable {f : FiniteState} {T P trial : Nat} {d : Int}

theorem arithmetic (hp : 0<P) (h : Affine f.toState T P d) :
    8≤d ∧ d≤P ∧ P%2=0 := by
  have hb := bounds hp h
  have hh : Wall.Driven f.toState f.black T P :=
    ⟨hp,_,_,reference f,affine_iff.mp ⟨d,h⟩⟩
  exact ⟨hb.1,hb.2,Wall.parity hh⟩

theorem testAt_iff :
    testAt f T P d trial=true ↔ Affine f.toState T P d := by
  rw [testAt]
  by_cases hz : P=0
  · rw [ite_eq_left hz,hz,decide_eq_true_eq,at_zero]
  have hp : 0<P := by omega
  rw [ite_eq_right hz]
  split
  · split
    · rename_i hv
      exact ⟨fun _ => valid hp hv,fun _ => rfl⟩
    exact complete hp
  rename_i hh
  exact ⟨fun h => by contradiction,fun h => (hh (arithmetic hp h)).elim⟩

theorem test_iff : test f T P d=true ↔ Affine f.toState T P d := testAt_iff

theorem unique (h : Affine f.toState T P d) : required f T P=d := by
  rw [required,balance,Int.zero_add]
  exact h T (Nat.le_refl _)

theorem solve_iff : solve f T P=some d ↔ Affine f.toState T P d := by
  unfold solve
  dsimp only
  split
  · rename_i ht
    have hh := test_iff.mp ht
    exact ⟨fun he => (Option.some.inj he) ▸ hh,fun h => congrArg some (unique h)⟩
  rename_i ht
  constructor
  · intro he
    contradiction
  intro h
  rw [unique h] at ht
  exact (ht (test_iff.mpr h)).elim

theorem rejected : solve f T P=none ↔ ¬∃ d, Affine f.toState T P d := by
  constructor
  · rintro hh ⟨d,hd⟩
    rw [solve_iff.mpr hd] at hh
    contradiction
  intro hn
  cases he : solve f T P with
  | none => rfl
  | some d => exact (hn ⟨d,solve_iff.mp he⟩).elim

end LangtonsAnt.SignTrace.AffineCheck
