import RosterWitness

/-!
# Every aligned truth source contributes a bounded index, in all orientations
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def Covered (s : State) (T : Nat) (m : List Bool) :=
  let p := half m.length
  ∃ r k i, (r,k)∈pool m ∧ i+k≤limit p (fee m) ∧
    Aligned s (chosen m r) (first T (anchor m) p i)

variable {s : State} {v : View} {T : Nat} {m : List Bool}

theorem Covered.unyaw (h : Covered (rotateState .east s) T m) :
    Covered s T m := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := h
  refine ⟨r,k,i,hr,hi,fun n => ?_⟩
  exact (rotate_readColor .east s _).symm.trans (ha n)

theorem east_cover (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    Covered v.s T m := by
  let p := half m.length
  let d := anchor m
  let a := fee m
  have ho : Occurs m := ⟨hq,v,T,hl,hh⟩
  obtain ⟨_,ha,hf⟩ := anchor_data ho.mark
  have hx := rails hh hl hq ha he
  rw [hf] at hx
  obtain ⟨i,j,_,hj,hi,_,hv,_,hr⟩ := Rail.source (v:=v) hx
  obtain ⟨r,hb,hc⟩ := hv.copy
  have hm := keep_rail hc hv
  have hu : launch (T+d) p+tick p i=T+(d+1)+tick p (p+i) := by
    rw [tick_add];unfold launch;omega
  have hjm : Matches (chosen m r) p a j := fun n _ => hc.repeat hr n
  have hclean : Clean m p a d r := by
    refine ⟨⟨j,hj,by unfold p a;omega,hjm⟩,?_⟩
    intro k hk hs
    have hp := rail_pass hm hk hs
    exact ⟨hp,visible_copy hh hl hq hu hc hp.positive hp.sound.1⟩
  obtain ⟨k,hk⟩ := clean_success hclean
  have hs := first_le (attempt_iff.mp hk).1 hj hjm
  refine ⟨r,k,i,pool_iff.mpr ⟨ho.mark,price ho 0,price ho 1,hb,hk⟩,by omega,?_⟩
  intro n
  unfold readColor
  rw [run_add]
  exact hc.color n

theorem cover (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length) :
    Covered v.s T m := by
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact east_cover hh hl hq he
  | north =>
    exact (east_cover hh.yaw (v.yaw_legit hl) hq (by rw [View.yaw_facing,he];rfl)).unyaw
  | west =>
    exact (east_cover hh.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hq
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw
  | south =>
    exact (east_cover hh.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) hq
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw.unyaw

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Covered.unyaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.east_cover
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.cover
