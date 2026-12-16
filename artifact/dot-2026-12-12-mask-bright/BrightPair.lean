import BookCausal

/-!
# Each true rectangle escape forces the next two reads, in any orientation
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

def Whites (s : State) (t : Nat) :=
  readColor s (t+1)=false ∧ readColor s (t+1+1)=false

variable {s : State} {t : Nat} {v : View}

theorem Whites.unscrew (h : Whites (rotateState .east s) t) : Whites s t := by
  unfold Whites at *
  rwa [rotate_readColor,rotate_readColor] at h

theorem east_whites (hl : v.Legit) (hh : v.front t) (he : v.facing t=.east) :
    Whites v.s t := by
  have hf : Fresh (run v.s (t+1)) := by
    intro z hz
    change v.x (t+1)≤z.1 at hz
    rw [(v.east_at hh he).1] at hz
    exact View.blank_corner hl t z (.inl hz)
  have hw := white_pair hf he
  rw [read_at,read_at,Nat.add_zero] at hw
  exact hw

theorem record_whites (hl : v.Legit) (hh : v.front t) : Whites v.s t := by
  cases he : v.facing t with
  | east => exact east_whites hl hh he
  | north =>
    exact (east_whites (v.yaw_legit hl) ((v.yaw_front _).mpr hh)
      (by rw [View.yaw_facing,he];rfl)).unscrew
  | west =>
    exact (east_whites (v.yaw.yaw_legit (v.yaw_legit hl))
      ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr hh))
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)).unscrew.unscrew
  | south =>
    exact (east_whites (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      ((v.yaw.yaw.yaw_front _).mpr ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr hh)))
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)).unscrew.unscrew.unscrew

theorem consecutive (hl : v.Legit) (hh : v.front t) (hn : v.front (t+1)) :
    readColor v.s (t+1)=false ∧ readColor v.s (t+2)=false ∧
    readColor v.s (t+3)=false :=
  ⟨(record_whites hl hh).1,record_whites hl hn⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.Whites.unscrew
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.east_whites
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.record_whites
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.consecutive
