import LaunchOrigin

/-!
# Distinct allowable extra sets give inequivalent initial states

Here equivalence uses only the rotations and translations of the
physical ant, not arbitrary permutations of sites. An unordered set
of the required number of off-path slots is an exact parameter.
-/
namespace LangtonsAnt.Onset.Cost
set_option maxRecDepth 40000

theorem north_only (r d : Direction) (h : d=rotateDir r d) : r=.north := by
  cases r <;> cases d <;> first | rfl | contradiction | simp [rotateDir,Direction.right,Direction.left] at h

theorem neutral (w : State) : pose .north (0,0) w=w := by
  rw [pose,translate_zero]
  rfl

theorem distinguish {x y : List Point} {t g R S : Nat}
    (hx : x.Nodup) (hy : y.Nodup) (sx : x ⊆ slots (103-g) R S) (sy : y ⊆ slots (103-g) R S) :
    (∃ d q, origin t g x=pose d q (origin t g y)) ↔ List.Perm x y := by
  let i := 103-g
  have hi : i<104 := by unfold i;omega
  constructor
  · rintro ⟨d,q,h⟩
    have a := congrArg (fun r => run r t) h
    change run (origin t g x) t=run (pose d q (origin t g y)) t at a
    rw [pose_run,origin,origin,run_back,run_back] at a
    have hd : opposite (run guide i).dir=rotateDir d (opposite (run guide i).dir) :=
      congrArg State.dir a
    have ed := north_only _ _ hd
    subst d
    have hp : (run guide i).pos=addPoint q (run guide i).pos := congrArg State.pos a
    have eq : q=(0,0) := by
      have hx' := congrArg Prod.fst hp
      have hy' := congrArg Prod.snd hp
      apply Prod.ext <;> simp only [addPoint] at hx' hy' ⊢ <;> omega
    subst q
    rw [neutral] at a
    apply (List.perm_ext_iff_of_nodup hx hy).mpr
    intro p
    have he : p ∈ front i ++ x ↔ p ∈ front i ++ y := by
      have hb : decide (p ∈ front i ++ x)=decide (p ∈ front i ++ y) :=
        congrArg (fun w => w.board p) a
      rw [← decide_eq_true_iff (p:=p ∈ front i ++ x),hb,decide_eq_true_iff]
    by_cases ha : Active i p
    · have nx : p ∉ x := fun h => ((slots_mem _ _ _ p).mp (sx h)).2.2 ha
      have ny : p ∉ y := fun h => ((slots_mem _ _ _ p).mp (sy h)).2.2 ha
      simp [nx,ny]
    · have hn : p ∉ front i := fun h => ha (((front_exact hi p).mp h).1)
      simpa only [List.mem_append,hn,false_or] using he
  · intro h
    refine ⟨.north,(0,0),?_⟩
    rw [neutral]
    have eq : decorated i x=decorated i y := by
      refine same_state ?_ rfl rfl
      funext p
      change decide (p ∈ front i ++ x)=decide (p ∈ front i ++ y)
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff,decide_eq_true_iff,List.mem_append,List.mem_append,
        h.mem_iff]
    change back (decorated i x) t=back (decorated i y) t
    rw [eq]

end LangtonsAnt.Onset.Cost
