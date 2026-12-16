import SpindleStamp

/-!
# The label check is complete at the chosen residue of every normalized source
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Punch.Bright

variable {m l w : List Bool} {T i k z : Nat} {v : View}

def label (m : List Bool) (z k : Nat) := wordAt m (decode m z,k)

theorem actual_accept (h : Pattern v T m) (hl : v.Legit) (hm : Primitive m)
    (hd : East v T m) (i k : Nat) :
    let p := half m.length
    let U := first T (anchor m) p i
    Accept m (actual v T m i) k ↔
      (∃ w, HighwayFrom v.s U (tick p k) w) ∧ Minimal v.s (tick p k) := by
  refine Iff.trans ?_ (actual_first h hl hm hd i k)
  refine ⟨And.left,fun hc => ⟨hc,?_,?_⟩⟩
  · exact (show Occurs m from ⟨hm.1,v,T,hl,h⟩).mark
  obtain ⟨_,_,_,_,hp⟩ := graph_test hc
  have hu : first T (anchor m) (half m.length) i=
      T+(anchor m+1)+tick (half m.length) (half m.length+i) := by
    rw [tick_add];unfold first launch;omega
  have hcopy := copy_at h hl (rails_at h hl hm.1 hd i)
  exact seen_iff.mpr (visible_copy h hl hm.1 hu hcopy hp.positive hp.sound.1)

theorem east (hm : Primitive m) (hl : v.Legit) (h : Pattern v T m)
    (hw : Primitive w) (ht : Timed v.s T w) (hd : East v T m) :
    ∃ z k, Accept m z k ∧ label m z k=w := by
  let p := half m.length
  let d := anchor m
  have ho : Occurs m := ⟨hm.1,v,T,hl,h⟩
  obtain ⟨k,hk,_,hp⟩ := joint_bound hm h hl hw ht
  obtain ⟨i,_,hi⟩ := residue hk p
  let U := first T d p i
  let z := actual v T m i
  have ha : Aligned v.s (body m z) U := aligned h hl hm.1 hd i
  have hv := ha.start (ht.later (by unfold U first launch;omega : T≤U) ha)
  have hs := ht.minimal hw
  rw [hp] at hv hs
  have he := (actual_accept h hl hm hd i k).mpr ⟨⟨_,hv⟩,hs⟩
  have hsync : ∃ j, U+stampAt m k=T+w.length*j := by
    rw [hp]
    exact phase_time (anchor_data ho.mark).1 hi T
  have heq := (ht.sync ha hsync).block
  rw [hp] at heq
  exact ⟨z,k,he,heq⟩

theorem representative (hm : Primitive m) (hj : Joint m w) :
    ∃ z k, Accept m z k ∧ label m z k=w := by
  obtain ⟨_,hw,v,T,hl,h,ht⟩ := hj
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact east hm hl h hw ht he
  | north =>
    exact east hm (v.yaw_legit hl) h.yaw hw (ht.rotate .east)
      (by unfold East;rw [View.yaw_facing,he];rfl)
  | west =>
    exact east hm (v.yaw.yaw_legit (v.yaw_legit hl)) h.yaw.yaw hw
      ((ht.rotate .east).rotate .east) (by unfold East;rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact east hm (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) h.yaw.yaw.yaw hw
      (((ht.rotate .east).rotate .east).rotate .east)
      (by unfold East;rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.actual_accept
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.representative
