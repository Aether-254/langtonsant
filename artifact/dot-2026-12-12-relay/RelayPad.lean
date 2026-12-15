import RelaySpace
import TilesData

/-!
# Permanent invisible padding

Unselected sites are placed strictly to the right of the entire
infinite orbit. The observer may know the exact number of sites
and the starting pose, not merely a cap.
-/
namespace LangtonsAnt.Pigment.Relay
open Tiles Ledger Fuse
set_option maxHeartbeats 0
variable {xs : List Bool} {C : Nat} {p : Point}

def time (xs : List Bool) := latency xs.length (xs.count true)
def filler (xs : List Bool) (i : Nat) : Point := ((time xs:Int)+105+i,0)
def padded (xs : List Bool) (C : Nat) : FiniteState :=
  {(initial xs) with black := (initial xs).black ++
    (List.range (C-xs.count true)).map (filler xs)}

theorem prior (xs : List Bool) (n : Nat) :
    (run (initial xs).toState n).pos.1≤(time xs:Int)+104 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤time xs+104
    · have e := (reach (initial xs).toState n).2
      change _ ≤ (0:Int)+n at e
      omega
    have l : time xs≤n-104 := by omega
    have e := ((standard checked xs).1 (n-104) l).1
    rw [show n-104+104=n by omega] at e
    have a := ih (n-104) (by omega)
    rw [e]
    change _ + (-2:Int)≤_
    omega

theorem unique_pad (xs : List Bool) (C : Nat) : (padded xs C).black.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(markers _).1,?_,?_⟩
  · apply List.nodup_range.map
    intro i j b e
    simp only [filler,Prod.mk.injEq] at e
    exact b (by omega)
  intro p m q a e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  have b := left m
  rw [e] at b
  simp [filler] at b
  omega

theorem mass (l : xs.count true≤C) : (padded xs C).black.length=C := by
  simp [padded,(markers xs).2]
  omega

theorem invisible (xs : List Bool) (C : Nat) :
    EqualReads (padded xs C).toState (initial xs).toState := by
  intro k
  have a : Same (padded xs C).toState (initial xs).toState (k+1) := by
    apply (cylinder (s:=(padded xs C).toState) (t:=(initial xs).toState) rfl rfl).mpr
    intro j _
    apply decide_eq_decide.mpr
    rw [padded,List.mem_append]
    refine or_iff_left ?_
    intro m
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    have b := prior xs j
    rw [←e] at b
    simp [filler] at b
    omega
  exact a k (Nat.lt_succ_self _)

theorem padded_standard (xs : List Bool) (C : Nat) : EventuallyStandard (padded xs C).toState := by
  refine ⟨time xs,_,diagonal_rotated_southwest _,standard_of_trace ?_⟩
  intro k
  rw [invisible xs C]
  exact (standard checked xs).2 k

theorem full (h : xs.count true=C) : padded xs C=initial xs := by
  simp [padded,h]

#print axioms prior
#print axioms unique_pad
#print axioms mass
#print axioms invisible
#print axioms padded_standard
end LangtonsAnt.Pigment.Relay
