import KiteData

/-!
# The eight-step return

All five rear colors are those at the time the incoming head
is about to read the white origin. The path uses only the origin
and those five sites before it returns east to a black origin.
No other bit of the closed forward half-plane can change.
-/
namespace LangtonsAnt.Pigment.Bight
set_option maxHeartbeats 790000
variable {s : State} {p : Point}

def Rear (b : Board) :=
  b (0,-1)=false ∧ b (-1,-1)=false ∧ b (-1,0)=true ∧
  b (-2,0)=true ∧ b (-2,-1)=true

def touch : List Point := [(0,0),(0,-1),(-1,-1),(-1,0),(-2,0),(-2,-1)]
def pilot : FiniteState := ⟨[(-1,0),(-2,0),(-2,-1)],(0,0),.east⟩

theorem check :
    (∀ i : Fin 8, (pilot.run i.val).pos∈touch) ∧
    (pilot.run 8).pos=(0,0) ∧ (pilot.run 8).dir=.east ∧
    (0,0)∈(pilot.run 8).black := by decide

theorem inside (m : p∈touch) : weight p≤0 ∧ (0≤weight p → p=(0,0)) := by
  simp only [touch,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem agree (e : Rear s.board) (a : s.board (0,0)=false) (m : p∈touch) :
    s.board p=pilot.toState.board p := by
  simp only [touch,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2.1
  exact e.2.2.2.2

theorem within (i : Nat) (l : i<8) : (run pilot.toState i).pos∈touch := by
  rw [←FiniteState.toState_run]
  exact check.1 ⟨i,l⟩

structure Return (s : State) : Prop where
  path : ∀ i<8, (run s i).pos∈touch
  at_origin : (run s 8).pos=(0,0)
  east : (run s 8).dir=.east
  black : (run s 8).board (0,0)=true

theorem circle (x : s.pos=(0,0)) (d : s.dir=.east) (e : Rear s.board)
    (a : s.board (0,0)=false) : Return s := by
  have h : Fuse.Same s pilot.toState 8 :=
    (Fuse.cylinder (s:=s) (t:=pilot.toState) x d).mpr
      fun i l => agree e a (within i l)
  obtain ⟨u,v,b⟩ := Fuse.route (s:=s) (t:=pilot.toState) x d h
  have w := (b (0,0)).mpr (agree e a (List.mem_cons_self ..))
  rw [←FiniteState.toState_run] at u v w
  refine ⟨?_,u.trans check.2.1,v.trans check.2.2.1,w.trans (decide_eq_true check.2.2.2)⟩
  intro i l
  have q := (Fuse.route (s:=s) (t:=pilot.toState) (n:=i) x d
    (fun j t => h j (by omega))).1
  rw [q]
  exact within i l

theorem Return.frozen (a : Return s) (w : 0≤weight p) (u : p≠(0,0)) :
    (run s 8).board p=s.board p := by
  apply board_unchanged_of_avoids
  intro i l h
  have z := a.path i l
  rw [h] at z
  exact u ((inside z).2 w)

#print axioms check
#print axioms inside
#print axioms circle
#print axioms Return.frozen
end LangtonsAnt.Pigment.Bight
