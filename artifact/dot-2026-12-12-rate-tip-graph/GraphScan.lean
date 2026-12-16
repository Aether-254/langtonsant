import FringeSowing

/-!
# A finite lookahead checker with regenerated white walls
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

def inBox (m : Nat) (s : State) (X Y : Int) :=
  (List.range (delay m)).all (fun j =>
    decide ((run s j).pos.1≤X ∧ Y≤(run s j).pos.2))

def arrive (b : Bool) (s : State) (X Y : Int) :=
  decide (s.dir=face b ∧ (if b then s.pos.2=Y else s.pos.1=X))

def scan (m : Nat) : Nat → Bool → State → Int → Int → Bool
  | 0,_,_,_,_ => true
  | n+1,b,s,X,Y =>
    inBox m s X Y &&
      (arrive (!b) (run s (delay m)) (nextX b X) (nextY b Y) &&
       scan m n (!b) (run s (delay m)) (nextX b X) (nextY b Y))

variable {m n : Nat} {b : Bool} {s : State} {X Y : Int}

theorem box_iff : inBox m s X Y=true ↔
    ∀ j<delay m, (run s j).pos.1≤X ∧ Y≤(run s j).pos.2 := by
  simp [inBox]

theorem arrive_iff : arrive b s X Y=true ↔
    s.dir=face b ∧ (if b then s.pos.2=Y else s.pos.1=X) := by
  rw [arrive,decide_eq_true_eq]

theorem next_walls (h : Interval m b s X Y) (hw : Walls s X Y) :
    Walls (run s (delay m)) (nextX b X) (nextY b Y) := by
  intro p hp
  apply hw.kept h.inside
  cases b <;> simp [nextX,nextY] at hp <;> omega

theorem seal_wall (hw : Walls s X Y) (hd : s.dir=face (!b))
    (hp : if !b then s.pos.2=nextY b Y else s.pos.1=nextX b X) :
    Start (!b) s (nextX b X) (nextY b Y) := by
  refine ⟨hd,hp,?_⟩
  intro p hh
  apply hw
  cases b <;> simp [nextX,nextY] at hh <;> omega

theorem scan_iff (hs : Start b s X Y) (hw : Walls s X Y) :
    scan m n b s X Y=true ↔ Trail m b s X Y n := by
  induction n generalizing b s X Y with
  | zero => exact ⟨fun _ => .empty,fun _ => rfl⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,box_iff,arrive_iff]
    constructor
    · rintro ⟨hi,⟨hd,hp⟩,hn⟩
      have h : Interval m b s X Y := ⟨hs,hi,seal_wall (hw.kept hi) hd hp⟩
      exact .add h ((ih h.after (next_walls h hw)).mp hn)
    intro p
    cases p with
    | add h q =>
      exact ⟨h.inside,⟨h.after.heading,h.after.onEdge⟩,
        (ih h.after (next_walls h hw)).mpr q⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.box_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.arrive_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.next_walls
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.seal_wall
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.scan_iff
