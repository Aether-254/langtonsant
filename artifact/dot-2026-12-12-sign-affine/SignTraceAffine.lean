import SignAffineCut

/-!
# Exact finite-prefix reduction for scalar Hamming steps

The prefix includes the equation at U. It thereby fixes the
constant d of the infinite remainder, which need not be inferred
from any earlier phase.
-/

namespace LangtonsAnt.SignTrace.AffineCheck
open BlackCountBound.Sluice.HueMarks (cost)

def Through (f : FiniteState) (T U P : Nat) (d : Int) :=
  ∀ i, T≤i → i≤U → (cost f.toState (i+P):Int)-cost f.toState i=d

def Guard (f : FiniteState) (T U P : Nat) (d : Int) :=
  Through f T U P d ∧ Away f U ∧ ∃ v, HighwayFrom f.toState U P v

variable {f : FiniteState} {s : State} {T U P : Nat} {d : Int}

theorem through (h : Affine f.toState T P d) (U : Nat) : Through f T U P d :=
  fun i hi _ => h i hi

theorem bound (s : State) (T P : Nat) :
    (cost s (T+P):Int)-cost s T≤P := by
  induction P with
  | zero => simp
  | succ P ih =>
    have he := difference s (T+P)
    unfold increment turnSign at he
    rw [←Nat.add_assoc]
    split at he <;> omega

theorem bounds (hp : 0<P) (h : Affine f.toState T P d) : 8≤d ∧ d≤P := by
  refine ⟨growth f.finiteSupport hp h,?_⟩
  rw [←h T (Nat.le_refl _)]
  exact bound _ _ _

theorem at_zero : Affine s T 0 d ↔ d=0 := by
  constructor
  · intro h
    have hh := h T (Nat.le_refl _)
    simpa using hh.symm
  rintro rfl i _
  simp

theorem net (hp : 0<P) (h : Affine f.toState T P d) :
    d=wordGrowthInt P (fun j => readColor f.toState (cut f T P+j)) := by
  have hh := (forced (f:=f) hp (affine_iff.mp ⟨d,h⟩)).1
  rw [←h _ (starts f T P),sum]
  exact congrArg (wordGrowthInt P) (funext fun _ => aligned hh _ (by omega))

theorem sufficient (hu : T≤U) (hg : Guard f T U P d) : Affine f.toState T P d := by
  obtain ⟨he,ha,v,hv⟩ := hg
  have hs : Repeats (signal f.toState.board f.toState) U P := by
    intro i hi
    rw [aligned ha _ (by omega),aligned ha _ hi,hv.reads_periodic hi]
  obtain ⟨d',hd'⟩ := affine_iff.mpr hs
  have eq : d'=d := (hd' U (Nat.le_refl _)).symm.trans (he U hu (Nat.le_refl _))
  intro i hi
  by_cases hx : i≤U
  · exact he _ hi hx
  exact (hd' _ (by omega)).trans eq

theorem necessary (hp : 0<P) (h : Affine f.toState T P d) :
    Guard f T (cut f T P) P d :=
  ⟨through h _,forced hp (affine_iff.mp ⟨_,h⟩)⟩

theorem exact_cut (hp : 0<P) : Guard f T (cut f T P) P d ↔ Affine f.toState T P d :=
  ⟨sufficient (starts _ _ _),necessary hp⟩

end LangtonsAnt.SignTrace.AffineCheck
