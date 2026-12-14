import PelagicPressure
import RayWall

/-!
# A universal factor of three across an even layer

A visit reaching neither of the two ports of the cheaper side is a
black bounce. Every such visit consumes a distinct white predecessor
in the same translation class. This argument has no lane-count limit.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Current Wall
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem missed (r : Nat → Bool) (l : List Nat) (s : Bool) :
    l.length ≤ (l.filter (fun i => alpha r i==s)).length +
      (l.filter (fun i => beta r i==s)).length +
      (l.filter (fun i => decide (alpha r i≠s ∧ beta r i≠s))).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases a : alpha r i <;> cases b : beta r i <;> cases s <;>
      simp only [List.filter_cons,a,b,List.length_cons,decide_eq_true_eq] at * <;>
      simp at * <;> omega

theorem even_bound (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : t%2=0) (s : Bool) :
    count P r t (!s) ≤ 3*count P r t s := by
  let l := (layerPhases P r t).filter (fun i => decide (alpha r i≠s ∧ beta r i≠s))
  have hd (i : Nat) (hi : i∈l) : i∈layerPhases P r t ∧ r i=true := by
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hi
    have hp := inDir_horizontal_eq r i
    rw [(mem_layerPhases.mp hm).2] at hp
    have he := of_decide_eq_true hc
    refine ⟨hm,?_⟩
    cases hw : r i
    · cases ho : inDir r i <;> cases s <;>
        simp [ho,hw,ht,alpha,beta,outDir,turn,Direction.right,Direction.horizontal] at hp he
    · rfl
  have hw := Ray.twin_charge h hz ((layerPhases_nodup _ _ _).filter _) hd
  have hv : visits P r t ≤ Spark.traffic P r t (alpha r) s + count P r t s + l.length :=
    missed r _ _
  rw [Spark.balance h hz] at hv
  have ha : count P r t s + count P r t (!s) = visits P r t := Spark.total _ _ _ _ _
  unfold count at *
  unfold l at hv
  omega

theorem neighbor_bound (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : t%2=1) (s : Bool) :
    count P r t s ≤ 3*count P r (neighbor t s) (!s) := by
  have hp := even_bound h hz (t:=edge t s) (by cases s <;> simp [edge] <;> omega) s
  have he : neighbor t s=edge (edge t s) s := by cases s <;> simp [neighbor,edge] <;> omega
  rw [he]
  unfold count at *
  rw [cut_count h hz] at hp ⊢
  exact hp

end LangtonsAnt.OddTransit.Pelagic
