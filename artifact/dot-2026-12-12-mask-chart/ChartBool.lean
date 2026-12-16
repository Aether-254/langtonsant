import ChartAccept

/-!
# An explicit array verifier: one edge and two local labels, plus a stamp only at breaks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

open Punch.Bright
attribute [local irreducible] Local

abbrev Table := Array (Nat × Nat)

/-- The default outside the supplied array is the trivial sink row. -/
def row (t : Table) (z : Nat) := t[z]?.getD (0,z)
def R (t : Table) (z : Nat) := (row t z).1
def B (t : Table) (z : Nat) := (row t z).2

def stamped (m : List Bool) (z k : Nat) :=
  m.contains true && seen (boxed (ticket m z)) m (anchor m) (tick (half m.length) k)

def inspect (m : List Bool) (t : Table) (z : Nat) :=
  let a := row t z
  decide (a.1<card m) && decide (a.2<card m) &&
    match advance m z with
    | none => a.1==0 && a.2==z
    | some y =>
      let c := row t y
      if a.1=0 then a.2==z && c.2==z && !stamped m z (c.1+1)
      else a.1==c.1+1 && a.2==c.2

def verify (m : List Bool) (t : Table) :=
  t.size==card m && (List.range (card m)).all (inspect m t)

variable {m : List Bool} {z k : Nat} {t : Table}

theorem stamped_iff : stamped m z k=true ↔ Stamp m z k := by
  simp [stamped,Stamp]

theorem inspect_iff : inspect m t z=true ↔
    (R t z<card m ∧ B t z<card m) ∧ Local (advance m) (R t) (B t) z ∧
    ∀ k, Claim (advance m) (R t) z k → ¬Stamp m z k := by
  unfold inspect R B Local Claim
  cases advance m z with
  | none => simp
  | some y =>
    by_cases hz : (row t z).1=0
    · simp [hz,←stamped_iff]
    simp [hz]

theorem outside (ht : t.size=card m) (hz : card m≤z) :
    Local (advance m) (R t) (B t) z ∧ ∀ k, Claim (advance m) (R t) z k → ¬Stamp m z k := by
  have he : advance m z=none := by
    cases hx : advance m z with
    | none => rfl
    | some y => exact (Nat.not_lt_of_ge hz (closed m z y hx).1).elim
  have hr : t[z]?=none := Array.getElem?_eq_none (by omega)
  simp [Local,he,Claim,R,B,row,hr]

theorem verify_iff : verify m t=true ↔
    t.size=card m ∧ (∀ z<card m, R t z<card m ∧ B t z<card m) ∧ Failure m (R t) (B t) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,inspect_iff]
  constructor
  · rintro ⟨ht,hl⟩
    have hh (z : Nat) : Local (advance m) (R t) (B t) z ∧
        ∀ k, Claim (advance m) (R t) z k → ¬Stamp m z k := by
      by_cases hz : z<card m
      · exact (hl z hz).2
      exact outside ht (by omega)
    exact ⟨ht,fun z hz => (hl z hz).1,fun z => (hh z).1,fun z => (hh z).2⟩
  rintro ⟨ht,hb,hg,hs⟩
  exact ⟨ht,fun z hz => ⟨hb z hz,hg z,hs z⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.stamped_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.inspect_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.outside
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.verify_iff
