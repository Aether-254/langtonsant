import PunchSearch

/-!
# A compressed return aligned to every original source
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def Reached (s : State) (T : Nat) (m : List Bool) :=
  let p := half m.length
  ∃ r k i, (r,k)∈thin m ∧ i+k≤count m ∧
    Aligned s (chosen m r) (first T (anchor m) p i)

variable {s : State} {v : View} {T : Nat} {m : List Bool}

theorem Reached.unyaw (h : Reached (rotateState .east s) T m) :
    Reached s T m := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := h
  refine ⟨r,k,i,hr,hi,fun n => ?_⟩
  exact (rotate_readColor .east s _).symm.trans (ha n)

theorem tight_east (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    Reached v.s T m := by
  let p := half m.length
  let d := anchor m
  let a := fee m
  have ho : Occurs m := ⟨hq,v,T,hl,hh⟩
  obtain ⟨_,ha,hf⟩ := anchor_data ho.mark
  have hx := rails hh hl hq ha he
  rw [hf] at hx
  obtain ⟨i,j,_,hj,hi,_,_,hr⟩ := pump hx
  let U := first T d p i
  have hy : Rail (run v.s U) p a := by
    unfold U first
    rw [run_add]
    exact hx.after i
  let z := tag p a (run v.s U)
  let r := expanded m z
  have hz : z<count m := tag_lt _ _ _
  have hb : r<limit p a := inflate_lt _ _ _
  have hc : Copy (run v.s U) (chosen m r) := copy hy
  have hm := keep_rail hc hy
  have hu : U=T+(d+1)+tick p (p+i) := by
    rw [tick_add];unfold U first launch;omega
  have hread : ∀ n, readColor (run v.s U) n=readColor (run v.s U) (n+tick p j) := by
    unfold U first
    rw [run_add]
    exact hr
  have hjm : Matches (chosen m r) p a j := fun n _ =>
    (hc.color n).symm.trans ((hread n).trans (hc.color (n+tick p j)))
  have hsiz : cap p a≤limit p a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  change i+j≤cap p a at hi
  have hclean : Clean m p a d r := by
    refine ⟨⟨j,hj,by omega,hjm⟩,?_⟩
    intro k hk hs
    have hp := rail_pass hm hk hs
    exact ⟨hp,visible_copy hh hl hq hu hc hp.positive hp.sound.1⟩
  obtain ⟨k,hk⟩ := clean_success hclean
  have hs := first_le (attempt_iff.mp hk).1 hj hjm
  have hpool : (r,k)∈pool m := pool_iff.mpr ⟨ho.mark,price ho 0,price ho 1,hb,hk⟩
  refine ⟨r,k,i,thin_iff.mpr ⟨hpool,z,hz,rfl⟩,?_,fun n => ?_⟩
  · change i+k≤cap p a
    omega
  rw [←read_at]
  exact hc.color n

theorem tight_cover (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length) :
    Reached v.s T m := by
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact tight_east hh hl hq he
  | north =>
    exact (tight_east hh.yaw (v.yaw_legit hl) hq (by rw [View.yaw_facing,he];rfl)).unyaw
  | west =>
    exact (tight_east hh.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hq
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw
  | south =>
    exact (tight_east hh.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) hq
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw.unyaw

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Reached.unyaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tight_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tight_cover
