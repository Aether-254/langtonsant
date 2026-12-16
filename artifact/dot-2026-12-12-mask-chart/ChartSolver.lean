import ChartBool

/-!
# Exact finite refutation certificates, including a constructive canonical chart
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

open Punch.Bright
attribute [local irreducible] Local

/-- Reference generator. The independent verifier does not run it. -/
def make (m : List Bool) : Table :=
  Array.ofFn fun z : Fin (card m) =>
    (depth (advance m) (card m) z.val,tip (advance m) (card m) z.val)

variable {l m : List Bool} {t : Table}

theorem size_pos (m : List Bool) : 0<card m := Nat.pow_pos (by decide)

theorem row_make (m : List Bool) (z : Nat) :
    row (make m) z=(depth (advance m) (card m) z,tip (advance m) (card m) z) := by
  by_cases hz : z<card m
  · simp [row,make,hz]
  have he : advance m z=none := by
    cases hx : advance m z with
    | none => rfl
    | some y => exact (hz (closed m z y hx).1).elim
  have hh := build (closed m) (size_pos m) z
  simp [Local,he] at hh
  simp [row,make,hz,hh.1,hh.2]

theorem make_valid (m : List Bool) :
    (make m).size=card m ∧
    (∀ z<card m, R (make m) z<card m ∧ B (make m) z<card m) ∧
    Guide (advance m) (R (make m)) (B (make m)) := by
  have hr : R (make m)=depth (advance m) (card m) := by funext z;simp [R,row_make]
  have hb : B (make m)=tip (advance m) (card m) := by funext z;simp [B,row_make]
  rw [hr,hb]
  exact ⟨by simp [make],fun _ hz => bounded (closed m) (size_pos m) hz,
    build (closed m) (size_pos m)⟩

theorem claims (m : List Bool) (z k : Nat) :
    Claim (advance m) (R (make m)) z k ↔ Head (advance m) z k := by
  have hr : R (make m)=depth (advance m) (card m) := by funext w;simp [R,row_make]
  rw [hr]
  exact canonical (closed m) (size_pos m)

theorem reject (hv : verify (shrink l) t=true) : ¬Occurs l := by
  have hf := (verify_iff.mp hv).2.2
  exact (negative hf.1).mpr hf

theorem deterministic (l : List Bool) :
    verify (shrink l) (make (shrink l))=true ↔ ¬Occurs l := by
  refine ⟨reject,fun hn => ?_⟩
  obtain ⟨hs,hb,hg⟩ := make_valid (shrink l)
  exact verify_iff.mpr ⟨hs,hb,(negative hg).mp hn⟩

theorem exact_negative (l : List Bool) :
    (¬Occurs l) ↔ ∃ t, verify (shrink l) t=true :=
  ⟨fun h => ⟨_,(deterministic l).mpr h⟩,fun ⟨_,hv⟩ => reject hv⟩

theorem budget (hv : verify m t=true) :
    ((List.range (card m)).map (cost (advance m) (R t))).sum≤card m :=
  total (closed m) (verify_iff.mp hv).2.2.1

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.size_pos
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.row_make
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.make_valid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.claims
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.reject
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.deterministic
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.exact_negative
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.budget
