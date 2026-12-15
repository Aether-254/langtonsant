import LedgerClose
import LedgerConfirm
import ChordDecision

/-!
# Executable positive verdicts from a cap and a finite read prefix

Use the certified footprint checker at the reconstructed minimal
realization. Periods are positive; by an onset bound T means at some
time ≤T. Rejection by these functions means insufficient evidence
for a positive verdict, not a proof of non-translation.
-/
namespace LangtonsAnt.Pigment.Ledger
open Oblique
set_option maxHeartbeats 0
variable {T P B C n : Nat} {f : FiniteState} {v : Point}

def fixed (T P : Nat) (f : FiniteState) : Bool :=
  Footprint.check f T P (Chord.offset f T P)

def bounded (T B : Nat) (f : FiniteState) : Bool :=
  (List.range B).any fun k => fixed T (k+1) f

def clockTest (T P C : Nat) := confirm (fixed T P) C
def familyTest (T B C : Nat) := confirm (bounded T B) C

theorem fixed_iff (p : 0<P) (f : FiniteState) :
    fixed T P f=true ↔ Clock T P f.toState := by
  rw [fixed,Footprint.check_iff p]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨⟨a,b⟩,h⟩
  rw [Chord.offset_eq h]
  exact h

theorem bounded_iff (f : FiniteState) :
    bounded T B f=true ↔ By T B f.toState := by
  simp only [bounded,List.any_eq_true,List.mem_range,fixed_iff (Nat.succ_pos _)]
  constructor
  · rintro ⟨k,l,h⟩
    exact ⟨k+1,by omega,by omega,h⟩
  rintro ⟨_|k,l,u,h⟩
  · omega
  exact ⟨k,by omega,h⟩

theorem clock_sound (p : 0<P) (u : f.black.length≤C) :
    clockTest T P C (tape f.toState n)=true ↔ Safe (Clock T P) f C n :=
  confirms (Separates.pinned (Clock.separates p)) (Clock.invariant _ _) (fixed_iff p) u

theorem family_sound (u : f.black.length≤C) :
    familyTest T B C (tape f.toState n)=true ↔ Safe (By T B) f C n :=
  confirms (By.pinned _ _) (By.invariant _ _) bounded_iff u

theorem family_exact (d : f.black.Nodup) (u : f.black.length≤C) :
    familyTest T B C (tape f.toState n)=true ↔
      By T B f.toState ∧ f.black.length=C ∧ Covered f n :=
  (family_sound u).trans (family d u).1

theorem clock_exact (p : 0<P) (d : f.black.Nodup) (u : f.black.length≤C) :
    clockTest T P C (tape f.toState n)=true ↔
      Clock T P f.toState ∧ f.black.length=C ∧ Covered f n :=
  (clock_sound p u).trans (clock p d u).1

theorem last_chance (d : f.black.Nodup) (u : f.black.length≤C) :
    (∃ n, familyTest T B C (tape f.toState n)=true) ↔
      familyTest T B C (tape f.toState (T+B*B))=true := by
  simp only [family_sound u]
  exact (when_family d u).1.trans (when_family d u).2.symm

theorem last_fixed (a : HighwayFrom f.toState T P v) (p : 0<P) (d : f.black.Nodup) :
    clockTest T P f.black.length (tape f.toState (T+cutoff P (stride v)))=true ↔ AllUsed f := by
  rw [clock_exact p d (Nat.le_refl _),and_iff_right (show Clock T P f.toState from ⟨v,a⟩),
    and_iff_right rfl]
  exact ⟨Covered.all,fun q => q.close a p⟩

#print axioms fixed_iff
#print axioms bounded_iff
#print axioms clock_sound
#print axioms family_sound
#print axioms family_exact
#print axioms clock_exact
#print axioms last_chance
#print axioms last_fixed
end LangtonsAnt.Pigment.Ledger
