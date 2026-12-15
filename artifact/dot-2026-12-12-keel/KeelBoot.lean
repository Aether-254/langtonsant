import KeelData
import KeelLift

/-!
# All four marks are exposed; the four-cell template is reusable
-/
namespace LangtonsAnt.Pigment.Keel
open Dock Fourteen Graft
set_option maxHeartbeats 700000
variable {K t : Nat} {r : Direction} {Y : Int} {p : Point} {f : FiniteState}

theorem located {j : Nat} (a : (f.run j).pos=p) :
    (run f.toState j).pos=p := by rw [←FiniteState.toState_run]; exact a

theorem marked : ∀ q∈starter.black, ∃ j∈[1,22,32,58], (run starter.toState j).pos=q := by
  intro q h
  have w := checked.2.2.2.2
  change q∈([(0,-1),(1,1),(2,2),(1,3)] : List Point) at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,located w.1⟩
  · exact ⟨22,by decide,located w.2.1⟩
  · exact ⟨32,by decide,located w.2.2.1⟩
  exact ⟨58,by decide,located w.2.2.2⟩

theorem usable : Template starter := by
  refine ⟨rfl,rfl,protected_run checked.1 checked.2.1,by decide,?_,
    ⟨207+102,(2,2),⟨.inl rfl,.inl rfl⟩,accepted checked.2.1⟩⟩
  intro q e
  obtain ⟨j,_,h⟩ := marked q e
  exact ⟨j,h⟩

theorem shell (a : Y.natAbs≤K) (e : p∈patch starter K r Y) :
    K<Palette.norm p ∧ Palette.norm p≤K+3 := by
  refine ⟨usable.exterior e,?_⟩
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp e
  have hq : 0≤q.1 ∧ q.1≤2 ∧ -1≤q.2 ∧ q.2≤3 := by
    change q∈([(0,-1),(1,1),(2,2),(1,3)] : List Point) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  rw [←Palette.norm_rotate r,Dock.forward]
  simp only [Palette.norm,addPoint,hub]
  omega

theorem exposure (a : Palette.radius f≤K) (z : Exit f.toState K t r Y)
    (e : p∈patch starter K r Y) :
    ∃ j∈[1,22,32,58], (run (attach f starter K r Y).toState (t+j)).pos=p := by
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨j,u,v⟩ := marked _ h
  exact ⟨j,u,by rw [(usable.pose a z j).1,v]⟩

#print axioms marked
#print axioms usable
#print axioms shell
#print axioms exposure
end LangtonsAnt.Pigment.Keel
