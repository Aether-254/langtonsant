import ChartBuild

/-!
# The ordered orbit charged to one break, or the empty list elsewhere
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

def cost (f : Nat → Option Nat) (r : Nat → Nat) (z : Nat) :=
  if r z=0 then
    match f z with
    | none => 0
    | some y => r y+1
  else 0

def part (f : Nat → Option Nat) (r : Nat → Nat) (z : Nat) :=
  (List.range (cost f r z)).map fun i => (walk f z i).getD z

variable {f : Nat → Option Nat} {r b : Nat → Nat} {y z k : Nat}

theorem cost_iff : Claim f r z k ↔ 0<k ∧ cost f r z=k := by
  unfold Claim cost
  cases he : f z <;> by_cases hr : r z=0 <;> simp [hr,eq_comm] <;> omega

theorem paid (hz : 0<cost f r z) : Claim f r z (cost f r z) :=
  cost_iff.mpr ⟨hz,rfl⟩

theorem part_size (f : Nat → Option Nat) (r : Nat → Nat) (z : Nat) :
    (part f r z).length=cost f r z := by simp [part]

theorem part_iff (h : Guide f r b) :
    y∈part f r z ↔ ∃ i<cost f r z, walk f z i=some y := by
  simp only [part,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hc := circuit h (paid (Nat.zero_lt_of_lt hi))
    obtain ⟨w,hw⟩ := before hc.2.1 (Nat.le_of_lt hi)
    exact ⟨i,hi,by rw [hw];rfl⟩
  rintro ⟨i,hi,hw⟩
  exact ⟨i,hi,by rw [hw];rfl⟩

theorem owner (h : Guide f r b) (hy : y∈part f r z) : b y=z := by
  obtain ⟨i,hi,hw⟩ := (part_iff h).mp hy
  exact home h (paid (Nat.zero_lt_of_lt hi)) hw

theorem distinct (h : Guide f r b) (z : Nat) : (part f r z).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  refine List.pairwise_iff_getElem.mpr (fun i j hi hj hij => ?_)
  have ht : j<cost f r z := (part_size f r z) ▸ hj
  obtain ⟨x,hx,he,hk⟩ := circuit_iff.mp (circuit h (paid (Nat.zero_lt_of_lt ht)))
  subst z
  simp [part,follows_walk hx]
  exact Turns.no_early_tie hx hk hij ht

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.cost_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.paid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.part_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.part_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.owner
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.distinct
