import FoldPlanSeed

/-!
# A transient test list: kernel data

These small mask-backed checks pertain to a list that does not itself
pass any translation test. The physical trajectory of its synthesized
seed and the subsequent normalized list orbit are studied separately.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample

def altered : List Int := [0,2,4,4,6,4,2,4,2,2,6,4,-4,2,6]

private def summary (n : Nat) :=
  let c := Code.observe n altered
  (c.valid,c.mark,c.height,c.time)

private def pose (j : Nat) :=
  let a := (Code.watch (Code.plant 102 altered).ant j).ant
  (a.pos,a.dir)

private theorem pose_eq (j : Nat) :
    pose j=((run (seed 102 altered) j).pos,(run (seed 102 altered) j).dir) := by
  have he := (Code.watch_spec (Code.plant 102 altered).ant j).1
  rw [(Code.plant_spec 102 altered).1] at he
  rw [←he];rfl

theorem altered_edge : Code.observe 102 altered=⟨early,1,2,true⟩ := by
  have hh : summary 102=(true,early,1,2) := by decide +kernel
  rw [summary] at hh
  cases he : Code.observe 102 altered with
  | mk l d q b =>
    rw [he] at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
    rfl

theorem altered_dead : live 101 altered=false := by
  have hh : (summary 101).1=false := by decide +kernel
  simp only [summary,Code.observe_eq] at hh
  exact hh

theorem altered_west : (run (seed 102 altered) 104).dir=.west := by
  have hh : (pose 104).2=.west := by decide +kernel
  simp only [pose_eq] at hh
  exact hh

theorem altered_one :
    ((run (seed 102 altered) 1).pos,(run (seed 102 altered) 1).dir)=((0,5),.south) ∧
    ((run (seed 102 altered) 105).pos,(run (seed 102 altered) 105).dir)=((2,7),.south) := by
  rw [←pose_eq,←pose_eq]
  exact ⟨by decide +kernel,by decide +kernel⟩

#print axioms altered_edge
#print axioms altered_dead
#print axioms altered_west
#print axioms altered_one

end LangtonsAnt.FreshPieces.Fold.Sample
