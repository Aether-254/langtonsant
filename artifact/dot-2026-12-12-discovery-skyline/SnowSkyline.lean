import SnowSkylineBounds

/-!
# Executable yes/no test with a finite witness on failure

No enumeration is required in the entire low-price branch or
when the necessary conditions for any intercept already fail.
For an explicit failure witness the separate champion search
has the proved finite horizon in every branch.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
open Survey
variable {p q a C D : Nat}

def accept (p q a C : Nat) :=
  if q≤p then true else if 11*p≤7*q then
    decide (6*q≤8*p+a ∧ 7*q≤8*p+C ∧ 10*q≤11*p+a+C)
  else if 6*q<8*p+a ∧ 2*(q-p)<a then
    decide (Fare.Word.maximum p q a (cut p q C)≤C)
  else false

theorem accept_iff (hp : 3*q≤5*p) :
    accept p q a C=true ↔ Spiral.Price p q a C := by
  unfold accept
  split
  next he =>
    refine ⟨?_,fun _ => rfl⟩
    intro _ f hf n
    have := (Fare.free (a:=a) he).finite f hf n
    omega
  next he =>
    split
    next hl =>
      rw [decide_eq_true_eq]
      exact (Glaze.affine hp hl a C).symm
    next hl =>
      split
      next ht =>
        rw [decide_eq_true_eq]
        exact capped (by omega) (by omega) ht.1 ht.2 (Nat.le_refl _)
      next ht =>
        refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
        intro h
        have hh := (Weave.high (by omega : 7*q<11*p)).mp ⟨C,h⟩
        exact (ht (hh.resolve_left he)).elim

def challenge (p q a C : Nat) :=
  Fare.Word.champion p q a (horizon p q a C)

theorem counterexample (hp : 3*q≤5*p) (h : accept p q a C=false) :
    let xs := challenge p q a C
    let f := Fare.Word.seed xs
    xs.length≤horizon p q a C ∧ f.black.Nodup ∧ Local f.toState (xs.length/2) ∧
    Review.Shows f.toState xs ∧ (∀ z, z∈f.black → Seen f.toState xs.length z) ∧
    p*xs.length+a*f.black.length+C<q*reach f.toState xs.length := by
  apply Fare.Word.witness (p:=p) (q:=q) (a:=a) (N:=horizon p q a C)
  apply Nat.lt_of_not_ge
  intro he
  have hh := (accept_iff hp).mpr ((horizon_iff hp).mp he)
  rw [h] at hh
  contradiction

theorem active_iff (hp : 3*q≤5*p) :
    accept p q a C=true ↔ Fare.Active p q a C :=
  (accept_iff hp).trans Fare.identical

#print axioms accept_iff
#print axioms counterexample
#print axioms active_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline

/-!
# Least intercept on the same domain

The two supporting finite starts at and below the rail endpoint
give a direct formula. Above that endpoint the strict admissible
branch needs just the cutoff evaluated at C=0 to find the least
intercept. This is a bound for exhaustive search, not a speed
claim for its execution.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
variable {p q a C D : Nat}

def least (p q a : Nat) : Option Nat :=
  if q≤p then some 0 else if 11*p≤7*q then
    if 6*q≤8*p+a then some (max (7*q-8*p) (10*q-(11*p+a))) else none
  else if 6*q<8*p+a ∧ 2*(q-p)<a then
    some (Fare.Word.maximum p q a (cut p q 0))
  else none

theorem threshold (hp : 3*q≤5*p) (h : least p q a=some D) :
    Spiral.Price p q a C ↔ D≤C := by
  unfold least at h
  split at h
  next he =>
    injection h with h₀
    refine ⟨fun _ => by omega,?_⟩
    intro _ f hf n
    have := (Fare.free (a:=a) he).finite f hf n
    omega
  next he =>
    split at h
    next hl =>
      split at h
      next ht =>
        injection h with hd
        exact (Glaze.affine hp hl a C).trans (by omega)
      next => contradiction
    next hl =>
      split at h
      next ht =>
        injection h with hd
        rw [←hd]
        exact (capped (by omega) (by omega) ht.1 ht.2 (shorter p q C)).symm
      next => contradiction

theorem absent (hp : 3*q≤5*p) :
    least p q a=none ↔ ¬∃ C, Spiral.Price p q a C := by
  constructor
  · intro h
    rw [Weave.exists_iff hp]
    unfold Weave.Admits
    unfold least at h
    split at h
    next => contradiction
    next he =>
      split at h
      next hl =>
        split at h
        next => contradiction
        next ht => omega
      next hl =>
        split at h
        next => contradiction
        next ht => omega
  intro hn
  cases h : least p q a with
  | none => rfl
  | some d => exact (hn ⟨d,(threshold hp h).mpr (Nat.le_refl _)⟩).elim

theorem optimal (hp : 3*q≤5*p) :
    least p q a=some C ↔ Spiral.Price p q a C ∧ ∀ D, Spiral.Price p q a D → C≤D := by
  refine ⟨fun h => ⟨(threshold hp h).mpr (Nat.le_refl _),fun _ => (threshold hp h).mp⟩,?_⟩
  rintro ⟨hc,hm⟩
  cases h : least p q a with
  | none => exact ((absent hp).mp h ⟨C,hc⟩).elim
  | some d =>
    have hd := (threshold hp h).mp hc
    have hh := hm d ((threshold hp h).mpr (Nat.le_refl _))
    rw [show d=C by omega]

#print axioms threshold
#print axioms absent
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
