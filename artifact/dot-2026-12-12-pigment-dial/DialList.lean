import DialRecover

/-!
# Every phase chart is finite and has a distinguished dot

The containing rectangle in coordinates (x, x+y) gives the crude
bound 14 × 11. The bound does not depend on running a reference
simulation in trusted code.
-/
namespace LangtonsAnt.Pigment.Dial
open Seal BoardTrace
set_option maxHeartbeats 0
variable {i : Fin 104}

theorem present (i : Fin 104) : ∃ p∈stencil i, p.1=(center i).1/2 := by
  apply level_present
  rw [col (model_fresh i) (reference_seen i) _ (Or.inl rfl),←face_eq,
      (face_pose i).2.2]
  unfold clip remainder
  omega

def pivot (i : Fin 104) : Point := (stencil i).headD (0,0)

theorem anchor (i : Fin 104) : pivot i∈stencil i := by
  obtain ⟨p,h,_⟩ := present i
  unfold pivot
  cases e : stencil i with
  | nil => rw [e] at h;contradiction
  | cons p rest => exact List.mem_cons_self

private theorem run_unique (k : Nat) : (model.run k).black.Nodup := by
  induction k with
  | zero =>
    change (crown.map (addPoint (-12,12))).Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ crown_sites.2.1
    intro p q ne eq
    apply ne
    simp only [addPoint,Prod.mk.injEq] at eq
    apply Prod.ext <;> omega
  | succ k ih =>
    change (toggleCells (model.run k).black (model.run k).pos).Nodup
    unfold toggleCells
    split
    · exact ih.filter _
    exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem stencil_nodup (i : Fin 104) : (stencil i).Nodup :=
  (run_unique (104*6+i.val)).filter _

private def grid (n : Nat) : Point :=
  let x := (n/11:Int)-6
  (x,(n%11:Int)-2-x)

theorem stencil_length (i : Fin 104) :
    0<(stencil i).length ∧ (stencil i).length≤154 := by
  have s : stencil i ⊆ (List.range 154).map grid := by
    intro p m
    obtain ⟨⟨a,b,c⟩,d⟩ := stencil_bounds m
    unfold weight at b c
    let k := ((p.1+6)*11+(p.1+p.2+2)).toNat
    apply List.mem_map.mpr
    refine ⟨k,List.mem_range.mpr (by unfold k;omega),?_⟩
    apply Prod.ext <;> simp only [grid,k] <;> omega
  have h := (stencil_nodup i).length_le_of_subset s
  rw [List.length_map,List.length_range] at h
  exact ⟨List.length_pos_of_mem (anchor i),h⟩

#print axioms present
#print axioms anchor
#print axioms stencil_nodup
#print axioms stencil_length
end LangtonsAnt.Pigment.Dial
