import SignCheckScan

/-!
# Exact bounded restart test

Compare disagreement bits at i and i+P for T≤i<U. Starting
from the balance at T, these U−T equalities propagate the affine
step through i=U inclusive, not merely through U−1.
-/

namespace LangtonsAnt.SignTrace.AffineCheck

def inspect (f : FiniteState) (T U P : Nat) (d : Int) :=
  let g := f.run T
  if march f.black g P 0=d then scan f.black g (f.run (T+P)) (U-T) else false

def verify (f : FiniteState) (T U P : Nat) (d : Int) :=
  if T≤U then if inspect f T U P d then geometry f U P else false else false

variable {f : FiniteState} {T U P : Nat} {d : Int}

theorem propagate (ht : T≤U) : Through f T U P d ↔
    lag f.toState P T=d ∧
      ∀ j, j<U-T → increment f.toState (T+j+P)=increment f.toState (T+j) := by
  constructor
  · intro h
    refine ⟨h T (Nat.le_refl _) ht,?_⟩
    intro j hj
    rw [←step]
    exact (h _ (by omega) (by omega)).trans (h _ (by omega) (by omega)).symm
  rintro ⟨he,hs⟩ i hi hu
  change lag f.toState P i=d
  obtain ⟨j,rfl⟩ := Nat.le.dest hi
  induction j with
  | zero => exact he
  | succ j ih =>
    have hh := hs j (by omega)
    rw [←Nat.add_assoc]
    exact ((step _ _ _).mpr hh).trans (ih (by omega) (by omega))

theorem inspect_iff (ht : T≤U) : inspect f T U P d=true ↔ Through f T U P d := by
  unfold inspect
  dsimp only
  rw [balance,Int.zero_add,propagate ht]
  split
  · rename_i h
    rw [compare_bits,and_iff_right h]
  rename_i h
  simp [h]

theorem verify_iff (hp : 0<P) :
    verify f T U P d=true ↔ T≤U ∧ Guard f T U P d := by
  rw [verify]
  by_cases ht : T≤U
  · rw [ite_eq_left ht,and_iff_right ht,Guard,←geometry_iff hp,←inspect_iff ht]
    cases inspect f T U P d <;> simp
  simp [ht]

theorem valid (hp : 0<P) (h : verify f T U P d=true) : Affine f.toState T P d := by
  obtain ⟨ht,hg⟩ := (verify_iff hp).mp h
  exact sufficient ht hg

theorem complete (hp : 0<P) :
    verify f T (cut f T P) P d=true ↔ Affine f.toState T P d := by
  rw [verify_iff hp,and_iff_right (starts _ _ _),exact_cut hp]

end LangtonsAnt.SignTrace.AffineCheck
