import SnowTelescopeBound
import SnowFareHorizon

/-!
# A finite discovery-price decision through the 4/5 boundary

The search, consistency checker, and witness constructors are
exactly those in Fare.Word. Only the cutoff and its proof change.
This file defines a separate interface; no search is run here.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Telescope
open Survey
variable {p q a B C D N : Nat} {s : State}

def cut (u C : Nat) :=
  let d := Quarter.offset (2*u)
  if d<2*(C+1) then 0 else (24*(d-2*(C+1))+77)/7

theorem shorter (u C : Nat) : cut u C≤cut u 0 := by
  unfold cut
  dsimp only
  split <;> split <;> omega

theorem covers (hp : 4*q≤5*p) (hq : p<q) (ha : 2*(q-p)<a)
    (hb : reach s N≤white s N+B)
    (h : p*N+a*B+C<q*reach s N) : N≤cut (q-p) C := by
  have hh := over hp hq ha hb h
  unfold cut
  dsimp only
  split <;> omega

theorem lower_offset (u : Nat) : Quarter.offset u≤Thirteen.offset u := by
  by_cases hu : u=0
  · subst u;decide
  unfold Quarter.offset Thirteen.offset
  omega

theorem reduced (u C : Nat) : cut u C≤Fare.cut u C := by
  have := lower_offset (2*u)
  unfold cut Fare.cut
  dsimp only
  split <;> split <;> omega

theorem capped (hp : 4*q≤5*p) (hq : p<q) (ha : 2*(q-p)<a)
    (hn : cut (q-p) C≤N) :
    Fare.Word.maximum p q a N≤C ↔ Spiral.Price p q a C := by
  refine ⟨?_,fun h => Fare.Word.restrict h N⟩
  intro h f hd n
  apply Nat.le_of_not_lt
  intro ht
  have hg := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  have hl := covers hp hq ha hg ht
  exact Nat.not_lt_of_ge (Fare.Word.finite_controls.mp h f hd n (by omega)) ht

def horizon (p q a C : Nat) :=
  if q≤p then 0 else if 2*(q-p)<a then cut (q-p) C else Fare.coilCut C

theorem horizon_iff (hp : 4*q≤5*p) :
    Fare.Word.maximum p q a (horizon p q a C)≤C ↔ Spiral.Price p q a C := by
  unfold horizon
  split
  next h =>
    have hh : Spiral.Price p q a C := by
      intro f hf n
      have := (Fare.free (a:=a) h).finite f hf n
      omega
    exact ⟨fun _ => hh,fun ha => Fare.Word.restrict ha 0⟩
  next h =>
    have hq : p<q := by omega
    split
    next hi => exact capped hp hq hi (Nat.le_refl _)
    next hi =>
      exact ⟨fun he => (Nat.not_lt_of_ge he (Fare.underpaid hq (by omega) C)).elim,
        fun g => Fare.Word.restrict g _⟩

def accept (p q a C : Nat) :=
  if q≤p then true else
    if 2*(q-p)<a then decide (Fare.Word.maximum p q a (cut (q-p) C)≤C) else false

theorem accept_iff (hp : 4*q≤5*p) :
    accept p q a C=true ↔ Spiral.Price p q a C := by
  unfold accept
  split
  next h =>
    refine ⟨?_,fun _ => rfl⟩
    intro _ f hf n
    have := (Fare.free (a:=a) h).finite f hf n
    omega
  next h =>
    split
    next hi =>
      rw [decide_eq_true_eq]
      exact capped hp (by omega) hi (Nat.le_refl _)
    next hi =>
      refine ⟨fun he => (Bool.false_ne_true he).elim,?_⟩
      intro he
      exact (hi ((Fare.necessary he).resolve_left h)).elim

def challenge (p q a C : Nat) := Fare.Word.champion p q a (horizon p q a C)

theorem counterexample (hp : 4*q≤5*p) (h : accept p q a C=false) :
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

def least (p q a : Nat) : Option Nat :=
  if q≤p then some 0 else if 2*(q-p)<a then
    some (Fare.Word.maximum p q a (cut (q-p) 0)) else none

theorem threshold (hp : 4*q≤5*p) (h : least p q a=some D) :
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
    next hi =>
      injection h with hd
      rw [←hd]
      exact (capped hp (by omega) hi (shorter (q-p) C)).symm
    next => contradiction

theorem absent (hp : 4*q≤5*p) :
    least p q a=none ↔ ¬∃ C, Spiral.Price p q a C := by
  rw [Quarter.exists_iff hp]
  by_cases he : q≤p
  · simp [least,he]
  by_cases hi : 2*(q-p)<a <;> simp [least,he,hi]

theorem optimal (hp : 4*q≤5*p) :
    least p q a=some C ↔ Spiral.Price p q a C ∧ ∀ D, Spiral.Price p q a D → C≤D := by
  refine ⟨fun h => ⟨(threshold hp h).mpr (Nat.le_refl _),fun _ => (threshold hp h).mp⟩,?_⟩
  rintro ⟨hc,hm⟩
  cases h : least p q a with
  | none => exact ((absent hp).mp h ⟨C,hc⟩).elim
  | some d =>
    have hd := (threshold hp h).mp hc
    have hh := hm d ((threshold hp h).mpr (Nat.le_refl _))
    rw [show d=C by omega]

/-- The old and new verdicts agree on the old domain. -/
theorem agree (hp : 13*q≤16*p) :
    accept p q a C=Fare.accept p q a C := by
  have h : accept p q a C=true ↔ Fare.accept p q a C=true :=
    (accept_iff (by omega)).trans (Fare.accept_iff hp).symm
  cases e : accept p q a C <;> cases e' : Fare.accept p q a C <;> simp [e,e'] at h ⊢

theorem agree_least (hp : 13*q≤16*p) :
    least p q a=Fare.least p q a := by
  cases e : least p q a with
  | none => exact ((Fare.absent hp).mpr ((absent (by omega)).mp e)).symm
  | some d => exact ((Fare.optimal hp).mpr ((optimal (by omega)).mp e)).symm

#print axioms shorter
#print axioms covers
#print axioms lower_offset
#print axioms reduced
#print axioms capped
#print axioms agree
#print axioms agree_least
#print axioms horizon_iff
#print axioms accept_iff
#print axioms counterexample
#print axioms threshold
#print axioms absent
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Telescope
