import CacheSolver

/-!
# Total first-return length and compressed decodes after local certification
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

open Punch.Bright Chart
attribute [local irreducible] Local

/-- One cost per graph vertex, zero away from breaks. -/
def charges (m : List Bool) (t : Table) :=
  (List.range (card m)).map (Chart.cost (advance m) (R t))

def breaks (ks : List Nat) := (ks.filter fun k => decide (0<k)).length

def decodes (m : List Bool) (ks : List Nat) := (ks.map (Weave.packets m)).sum

variable {m : List Bool} {t : Table} {k : Nat} {ks : List Nat}

theorem no_cost (m : List Bool) : Weave.packets m 0=0 := by
  rw [Weave.packets,Nat.zero_add]
  by_cases hd : Weave.stride m=0
  · simp [hd]
  exact Nat.div_eq_of_lt (by omega)

theorem costs (h : ∀ k∈ks, 0<k → 9≤Weave.stride m) :
    decodes m ks≤ks.sum ∧
    ks.sum≤Weave.stride m*decodes m ks ∧
    Weave.stride m*decodes m ks≤ks.sum+(Weave.stride m-1)*breaks ks ∧
    9*decodes m ks≤ks.sum+8*breaks ks := by
  induction ks with
  | nil => simp [decodes,breaks]
  | cons k ks ih =>
    obtain ⟨ha,hb,hc,he⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hr : decodes m (k::ks)=Weave.packets m k+decodes m ks := by simp [decodes]
    cases k with
    | zero =>
      have ht : breaks (0::ks)=breaks ks := by simp [breaks]
      rw [hr,no_cost,ht,List.sum_cons,Nat.zero_add,Nat.zero_add]
      exact ⟨ha,hb,hc,he⟩
    | succ k =>
      have ht : breaks ((k+1)::ks)=breaks ks+1 := by simp [breaks]
      have hd := h _ List.mem_cons_self (Nat.succ_pos k)
      have hp : 0<Weave.stride m := by omega
      have hh := Weave.sparse_count hd (k+1)
      have hl : k+1≤Weave.stride m*Weave.packets m (k+1) :=
        (Weave.needed hp).mp (Nat.le_refl _)
      have hu : Weave.stride m*Weave.packets m (k+1)≤k+1+Weave.stride m-1 :=
        Nat.mul_div_le _ _
      rw [hr,ht,List.sum_cons,Nat.mul_add (Weave.stride m),
        Nat.mul_succ (Weave.stride m-1)]
      omega

theorem aggregate (h : rows (card m) (advance m) t=true) :
    let ks := charges m t
    ks.sum≤card m ∧ decodes m ks≤ks.sum ∧
    ks.sum≤Weave.stride m*decodes m ks ∧
    Weave.stride m*decodes m ks≤ks.sum+(Weave.stride m-1)*breaks ks ∧
    9*decodes m ks≤ks.sum+8*breaks ks := by
  refine ⟨Chart.total (closed m) ((rows_iff (closed m)).mp h).2.2,costs ?_⟩
  intro k hk hp
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hk
  have hc := (safe (closed m) h hp).2.2
  obtain ⟨x,hx,_⟩ := circuit_iff.mp hc
  exact (Weave.maximum hx).1

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.no_cost
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.costs
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.aggregate
