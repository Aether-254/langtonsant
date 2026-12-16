import SpindleLift

/-!
# Every genuine marked source stays defined; first return pins its physical onset
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

def East (v : View) (T : Nat) (m : List Bool) :=
  v.facing (T+anchor m+tick (half m.length) (half m.length))=.east

variable {m : List Bool} {v : View} {T : Nat} {f : Nat → Option Nat} {x : Nat → Nat}

theorem rails_at (h : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (hd : East v T m) (i : Nat) :
    Rail (start v T m i) (half m.length) (fee m) := by
  have ho : Occurs m := ⟨hq,v,T,hl,h⟩
  obtain ⟨_,ha,hf⟩ := anchor_data ho.mark
  have hx := rails h hl hq ha hd
  rw [hf] at hx
  unfold start first
  rw [run_add]
  exact hx.after i

theorem east_path (h : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (hd : East v T m) : Path (advance m) (actual v T m) :=
  lift h hl (rails_at h hl hq hd)

theorem necessary (ho : Occurs m) : ∃ x, Path (advance m) x := by
  obtain ⟨hq,v,T,hl,h⟩ := ho
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact ⟨_,east_path h hl hq he⟩
  | north =>
    exact ⟨_,east_path h.yaw (v.yaw_legit hl) hq
      (by unfold East;rw [View.yaw_facing,he];rfl)⟩
  | west =>
    exact ⟨_,east_path h.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hq
      (by unfold East;rw [View.yaw_facing,View.yaw_facing,he];rfl)⟩
  | south =>
    exact ⟨_,east_path h.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) hq
      (by unfold East;rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)⟩

theorem excludes {rank : Nat → Nat} (hr : Falls (advance m) rank) : ¬Occurs m := by
  intro ho
  obtain ⟨x,hx⟩ := necessary ho
  exact hr.no_path hx

theorem shift_path (h : Path f x) (i : Nat) : Path f (fun j => x (i+j)) := by
  intro j
  exact h (i+j)

theorem aligned (h : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (hd : East v T m) (i : Nat) :
    Aligned v.s (body m (actual v T m i)) (first T (anchor m) (half m.length) i) := by
  intro n
  rw [←read_at]
  exact (copy_at h hl (rails_at h hl hq hd i)).color n

theorem actual_first (h : Pattern v T m) (hl : v.Legit) (hm : Primitive m)
    (hd : East v T m) (i k : Nat) :
    let p := half m.length
    let U := first T (anchor m) p i
    Circuit (advance m) (actual v T m i) k ↔
      (∃ w, HighwayFrom v.s U (tick p k) w) ∧ Minimal v.s (tick p k) := by
  have hx := shift_path (east_path h hl hm.1 hd) i
  exact (first_iff hx k).trans ((same_first hx k).symm.trans
    ((raw hx).marked (aligned h hl hm.1 hd i) hm h k))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.rails_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.east_path
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.necessary
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.excludes
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.shift_path
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.aligned
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.actual_first
