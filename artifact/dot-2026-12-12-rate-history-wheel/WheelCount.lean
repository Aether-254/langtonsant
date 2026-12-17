import WheelUnique

/-!
# 313 distinct infinite streams; 104 rotations in each nonzero family
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

def atlas := catalogue pulse 104

def family (m : Mode) := (List.range 104).map (fun j => view pulse m j)

variable {m n : Mode} {w : Nat → Bool}

theorem atlas_exact : atlas.Nodup ∧ atlas.length=313 :=
  ⟨distinct marked unique,catalogue_length _ _⟩

theorem family_mem : w ∈ family m ↔ ∃ j<104, w=view pulse m j := by
  simp only [family,List.mem_map,List.mem_range,eq_comm]

theorem family_exact (m : Mode) : (family m).Nodup ∧ (family m).length=104 := by
  refine ⟨Grid.image _ List.nodup_range ?_,by simp [family]⟩
  intro j hj k hk h
  exact (unique _ _ _ _ (List.mem_range.mp hj) (List.mem_range.mp hk) h).2

theorem separated (hm : w ∈ family m) (hn : w ∈ family n) : m=n := by
  obtain ⟨j,hj,rfl⟩ := family_mem.mp hm
  obtain ⟨k,hk,he⟩ := family_mem.mp hn
  exact mode_unique hj hk he

theorem atlas_mem : w ∈ atlas ↔ w=silent ∨ ∃ m, w ∈ family m := by
  simp only [atlas,in_catalogue,family_mem]

theorem nonzero (hw : w ∈ family m) : Nonempty w := by
  obtain ⟨j,hj,rfl⟩ := family_mem.mp hw
  exact marked _ _ hj

theorem periods (hw : w ∈ atlas) (hn : w≠silent) (q : Nat) : Cycle w q ↔ 104∣q := by
  obtain ⟨m,j,hj,rfl⟩ := (in_catalogue.mp hw).resolve_left hn
  exact cycle_iff m hj q

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.atlas_exact
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.family_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.family_exact
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.separated
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.atlas_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.nonzero
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.periods
