import RibbonForecast

/-!
# An exact bounded list of all future visits to one site.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Beacon

/-- For each residue the first coordinate gives at most one candidate.
Absolute value also proposes a point when the ray goes the wrong way;
the final equality filter rejects it. -/
def candidate (b : Beacon) (p : Point) (i : Nat) : Nat :=
  i+104*((p.1-(b.replay i).1.1).natAbs/2)

/-- All query offsets for p, enumerated by residue, not necessarily sorted. -/
def times (b : Beacon) (p : Point) : List Nat :=
  ((List.range 104).map (b.candidate p)).filter fun n => decide ((b.forecast n).1=p)

theorem candidate_exact (b : Beacon) (n : Nat) :
    b.candidate (b.forecast n).1 (n%104)=n := by
  have hs : b.velocity.1=2 ∨ b.velocity.1= -2 := (drift_ok _).1
  simp only [candidate,forecast]
  rcases hs with h|h <;> rw [h] <;> omega

theorem mem_times (b : Beacon) (p : Point) (n : Nat) :
    n∈b.times p ↔ (b.forecast n).1=p := by
  rw [times,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  intro he
  refine ⟨List.mem_map.mpr ⟨n%104,List.mem_range.mpr (by omega),?_⟩,he⟩
  rw [←he]
  exact b.candidate_exact n

theorem nodup (b : Beacon) (p : Point) : (b.times p).Nodup := by
  unfold times List.Nodup
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  apply List.nodup_range.imp_of_mem
  intro i j hi hj hn
  rw [List.mem_range] at hi hj
  intro he
  apply hn
  unfold candidate at he
  omega

theorem count_bound (b : Beacon) (p : Point) : (b.times p).length≤104 := by
  unfold times
  apply Nat.le_trans (List.length_filter_le _ _)
  simp

end Beacon

theorem EndPanel.times {s : State} {a b c d : Int} {t : Nat}
    (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (p : Point) (n : Nat) :
    n∈(observe s t).times p ↔ (run s (t+417+n)).pos=p := by
  rw [Beacon.mem_times,h.forecast proof hs hw]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Beacon.candidate_exact
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Beacon.mem_times
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Beacon.nodup
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Beacon.count_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.times
