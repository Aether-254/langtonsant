import RosterLaunch

/-!
# A retained representative for every paired phase, with no read-word rotation left over
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

variable {m w : List Bool} {v : View} {T : Nat}

theorem east_trace (hm : Primitive m) (hl : v.Legit) (h : Pattern v T m)
    (hw : Primitive w) (ht : Timed v.s T w)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    ∃ r k, (r,k)∈pool m ∧ wordAt m (r,k)=w := by
  let p := half m.length
  let d := anchor m
  have ho : Occurs m := ⟨hm.1,v,T,hl,h⟩
  obtain ⟨hd,ha,hf⟩ := anchor_data ho.mark
  have hx := rails h hl hm.1 ha he
  rw [hf] at hx
  obtain ⟨k,hk,hb,hp⟩ := joint_bound hm h hl hw ht
  obtain ⟨i,_,hi⟩ := residue hk p
  let U := first T d p i
  have hy : Rail (run v.s U) p (fee m) := by
    unfold U first
    rw [run_add]
    exact hx.after i
  obtain ⟨r,hr,hc⟩ := hy.copy
  obtain ⟨hpool,hal⟩ := post_accept (i:=i) hm hl h hw ht hk hb hp hr rfl hy hc
  have hsync : ∃ j, U+stampAt m k=T+w.length*j := by
    rw [hp]
    exact phase_time hd hi T
  have hb' := (ht.sync hal hsync).block
  rw [hp] at hb'
  exact ⟨r,k,hpool,hb'⟩

theorem joint_index (hm : Primitive m) (hj : Joint m w) :
    ∃ r k, (r,k)∈pool m ∧ wordAt m (r,k)=w := by
  obtain ⟨_,hw,v,T,hl,h,ht⟩ := hj
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact east_trace hm hl h hw ht he
  | north =>
    exact east_trace hm (v.yaw_legit hl) h.yaw hw (ht.rotate .east)
      (by rw [View.yaw_facing,he];rfl)
  | west =>
    exact east_trace hm (v.yaw.yaw_legit (v.yaw_legit hl)) h.yaw.yaw hw
      ((ht.rotate .east).rotate .east) (by rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact east_trace hm (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) h.yaw.yaw.yaw hw
      (((ht.rotate .east).rotate .east).rotate .east)
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.east_trace
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.joint_index
