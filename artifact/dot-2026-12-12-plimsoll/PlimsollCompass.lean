import PlimsollSets

/-!
# The rotated projection is charged to the same original marks

Choosing the strongest coordinate is harmless. The active
set is transported under rotation, including its initial
black condition and its strict query horizon.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

def axis (r : Direction) (p : Point) := (rotatePoint r p).1

def columns (r : Direction) (s : State) (N : Nat) := dirty (rotateState r s) N

theorem transported (r : Direction) (s : State) (N : Nat) :
    active (rotateState r s) N ⊆ (active s N).map (rotatePoint r) := by
  intro p h
  obtain ⟨⟨i,b,rfl⟩,x⟩ := active_iff.mp h
  rw [rotate_run] at x ⊢
  simp only [rotateState,rotatePoint_inverse] at x
  exact List.mem_map.mpr ⟨_,active_iff.mpr ⟨⟨i,b,rfl⟩,x⟩,rfl⟩

theorem enters {r : Direction} {p : Point} (h : p∈active s N) :
    rotatePoint r p∈active (rotateState r s) N := by
  obtain ⟨⟨i,b,rfl⟩,x⟩ := active_iff.mp h
  exact active_iff.mpr ⟨⟨i,b,by rw [rotate_run];rfl⟩,
    by simp only [rotateState,rotatePoint_inverse,x]⟩

theorem columns_iff {r : Direction} : U∈columns r s N ↔
    (∃ p∈active s N, axis r p=U) ∧ axis r s.pos<U ∧ U<axis r (run s N).pos := by
  unfold columns
  rw [dirty_iff,x,rotate_run]
  constructor
  · rintro ⟨⟨p,h,e⟩,v,w⟩
    obtain ⟨q,l,rfl⟩ := List.mem_map.mp (transported _ _ _ h)
    exact ⟨⟨q,l,e⟩,v,w⟩
  rintro ⟨⟨p,h,e⟩,v,w⟩
  exact ⟨⟨_,enters (r:=r) h,e⟩,v,w⟩

theorem projection (r : Direction) (s : State) (N : Nat) :
    (columns r s N).length≤(active s N).length := by
  have h := (simple (rotateState r s) N).1.length_le_of_subset (transported _ _ _)
  rw [List.length_map] at h
  exact Nat.le_trans (dirty_le _ _) h

theorem signed (u : EastClock) (r : Direction) (s : State) (N : Nat) :
    42*(axis r (run s N).pos-axis r s.pos)≤(N:Int)+321*((columns r s N).length+1:Int) := by
  have h := paid u (rotateState r s) N
  rw [x,rotate_run] at h
  exact h

#print axioms transported
#print axioms enters
#print axioms columns_iff
#print axioms projection
#print axioms signed
end LangtonsAnt.Foreland.Plimsoll
