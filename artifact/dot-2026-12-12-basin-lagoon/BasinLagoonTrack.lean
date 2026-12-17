import BasinLagoonSplit

/-!
# Narrowed rank profile and transport of a finite bill

Offset d=1 is inward from below; d=−1 is inward from above.
The residue test uses the x coordinate of each actual phase.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

def uses (s : State) (q : Bool) (P k : Nat) (r d : Int) (i : Nat) :=
  decide (((run s i).pos.1-d)%(k:Int) ∈ columns s q P k r)

def matching (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  (phases s q P (r+2*d) 0).filter (uses s q P k r d)

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

variable {d : Int}

theorem member : i∈matching s q P k r d ↔
    i<P ∧ rank s q i=r+2*d ∧ ((run s i).pos.1-d)%(k:Int) ∈ columns s q P k r := by
  simp only [matching,List.mem_filter,low,uses,decide_eq_true_eq,and_assoc]

theorem selected_column (h : March s q P k) (a : x∈contacts s q P b n r) :
    x%(k:Int) ∈ columns s q P k r := by
  obtain ⟨_,_,i,t,rfl⟩ := (contact h).mp a
  rw [Int.natCast_mul,Int.add_mul_emod_self_right]
  exact List.mem_map.mpr ⟨i,t,rfl⟩

theorem periodic (h : March s q P k) (r d : Int) (i : Nat) :
    uses s q P k r d (P+i)=uses s q P k r d i := by
  have v : ((run s (P+i)).pos.1-d)%(k:Int)=((run s i).pos.1-d)%(k:Int) := by
    rw [(h.step i).1,show (run s i).pos.1+(k:Int)-d=(run s i).pos.1-d+1*k by omega,
      Int.add_mul_emod_self_right]
  unfold uses
  simp only [v]

theorem bound (h : March s q P k) {c : Nat}
    (g : Credit c (Peak s q (west s P k b) (Delta.east s P k b n) r
      (fun t => t∈contacts s q P b n r))) :
    c ≤ (b+n+2*P+3)*(matching s q P k r 1).length := by
  obtain ⟨u,hu,rfl,m⟩ := g
  rw [matching,←Estuary.filtered h _ _ _ (periodic h r 1)]
  apply hu.length_le_of_subset
  intro i hi
  obtain ⟨_,a,z,t⟩ := m i hi
  rw [List.mem_filter,low,uses,decide_eq_true_eq]
  exact ⟨⟨h.times (by omega : (run s i).pos.1≤Delta.east s P k b n+1),by omega⟩,
    selected_column h t⟩

theorem size (s : State) (q : Bool) (P k : Nat) (r d : Int) :
    (matching s q P k r d).length≤(phases s q P (r+2*d) 0).length :=
  List.length_filter_le _ _

end LangtonsAnt.Basin.Lagoon
