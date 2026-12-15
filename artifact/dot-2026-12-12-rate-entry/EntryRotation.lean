import EntryFrame

/-!
# Rotation-independent read and transverse displacement tests

Height is measured in the direction to the left of the incoming
heading at the first arrival. Rotation, not reflection, preserves
both the reads and this signed convention.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

def side (d : Direction) (u v : Point) : Int :=
  match d with
  | .east => v.2-u.2
  | .south => v.1-u.1
  | .west => u.2-v.2
  | .north => u.1-v.1

def arrival (s : State) (n : Nat) :=
  (reads s n,side s.dir s.pos (run s n).pos)

theorem arrival_rotate (s : State) (r : Direction) (n : Nat) :
    arrival (rotateState r s) n=arrival s n := by
  have he : reads (rotateState r s) n=reads s n := by
    rw [reads,reads]
    exact List.map_congr_left (fun _ _ => rotate_readColor _ _ _)
  rw [arrival,arrival,he,rotate_run]
  congr 1
  change side (rotateDir r s.dir) (rotatePoint r s.pos) (rotatePoint r (run s n).pos)=_
  cases r <;> cases hd : s.dir <;>
    simp only [rotateDir,rotatePoint,Direction.left,Direction.right,side] <;> omega

variable {s : State} {a b : Int} {t n : Nat}

theorem Supported.opposite (h : Supported s a b) : Supported (rotateState .south s) (-b) (-a) := by
  intro p hp
  have hh := h (rotatePoint (inverseRotation .south) p) hp
  change a≤ -p.1 ∧ -p.1≤b at hh
  omega

theorem turn_end (s : State) (a b : Int) (t : Nat) :
    eastEnd (rotateState .south s) (-a) t= -westEnd s a t ∧
    westEnd (rotateState .south s) (-b) t= -eastEnd s b t := by
  have hr (j : Nat) : (run (rotateState .south s) j).pos.1= -(run s j).pos.1 := by
    rw [rotate_run];rfl
  simp only [eastEnd,westEnd,hr,Int.neg_neg,true_and]

theorem turn_record (s : State) (a b : Int) (t : Nat) :
    newColumn (rotateState .south s) (-b) (-a) t=newColumn s a b t := by
  obtain ⟨hu,hv⟩ := turn_end s a b t
  apply Bool.eq_iff_iff.mpr
  rw [newColumn,newColumn,hu,hv,rotate_run,decide_eq_true_eq,decide_eq_true_eq]
  change (- (run s (t+1)).pos.1< -eastEnd s b t ∨
    -westEnd s a t< -(run s (t+1)).pos.1) ↔ _
  omega

theorem Pair.opposite (h : Pair s a b t n) : Pair (rotateState .south s) (-b) (-a) t n := by
  obtain ⟨hu,hv⟩ := turn_end s a b t
  refine ⟨h.positive,?_,by rw [turn_record];exact h.left,by rw [turn_record];exact h.right,
    fun i hi hk => by rw [turn_record];exact h.between i hi hk⟩
  have hw := h.wide
  rw [width,hu,hv]
  unfold width at hw;omega

theorem Pair.rightward (h : Pair s a b t n) (hs : Supported s a b)
    (he : eastEnd s b t<(run s (t+1)).pos.1) :
    arrival (run s (t+1)) n∈table n := by
  have hh := (h.normal hs he).mem
  rw [center_reads,center_pos] at hh
  rw [arrival,(advance_east he).2]
  exact hh

theorem Pair.accepted (h : Pair s a b t n) (hs : Supported s a b) :
    arrival (run s (t+1)) n∈table n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · have hh : eastEnd (rotateState .south s) (-a) t <
        (run (rotateState .south s) (t+1)).pos.1 := by
      rw [(turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega
    have hm := h.opposite.rightward hs.opposite hh
    rwa [rotate_run,arrival_rotate] at hm
  exact h.rightward hs he

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.arrival_rotate
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.opposite
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.accepted
