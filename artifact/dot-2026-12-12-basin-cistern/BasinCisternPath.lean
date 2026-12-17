import BasinDockReport

/-!
# The hub of an eleven-read dimer

A BWWWW block puts the ant after five ticks at the same point
and heading as after its first tick. Thus two such blocks and
a black read trace a four-edge square, returning to the *same*
physical hub one step before and one step after the eleven reads.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

variable {s : State} {q : Bool} {x y r z w : Int} {i j n t : Nat}

theorem black (b : readColor s i=true) :
    (run s (i+1)).dir=(run s i).dir.left := by
  change turn (readColor s i) _=_
  rw [b];rfl

theorem next (s : State) (i : Nat) :
    (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl

theorem five (a : readColor s i=true) (b : readColor s (i+1)=false)
    (c : readColor s (i+2)=false) (d : readColor s (i+3)=false)
    (e : readColor s (i+4)=false) :
    (run s (i+5)).dir=(run s i).dir.left ∧
    (run s (i+5)).pos=move (run s i).pos (run s i).dir.left ∧
    (run s (i+4)).pos=(run s i).pos := by
  refine ⟨?_,?_,Buoy.orbit b c d⟩
  · rw [Buoy.white e,Buoy.white d,Buoy.white c,Buoy.white b,black a]
    cases (run s i).dir <;> rfl
  rw [Buoy.orbit c d e,next s i,black a]

structure Frame (s : State) (t : Nat) : Prop where
  hub : (run s (t+13)).pos=(run s (t+1)).pos
  first : (run s (t+2)).pos≠(run s (t+1)).pos
  gate : (run s (t+7)).pos≠(run s (t+1)).pos
  last : (run s (t+12)).pos≠(run s (t+1)).pos
  before : readColor s (t+1)=true → (run s t).pos=(run s (t+12)).pos
  after : readColor s (t+13)=true → (run s (t+14)).pos=(run s (t+2)).pos

theorem frame (p : Pattern s (t+2)) : Frame s t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,l⟩ := p
  obtain ⟨m,u,_⟩ := five a b c d e
  obtain ⟨v,z,_⟩ := five f g h i j
  have r := next s (t+1)
  have p' := next s (t+12)
  have f' := black l
  rw [m] at v z
  rw [v] at f'
  rw [u,r] at z
  rw [r] at u
  rw [z,f'] at p'
  have hub : (run s (t+13)).pos=(run s (t+1)).pos := by
    rw [p']
    cases (run s (t+2)).dir <;> simp [move,Direction.left] <;> omega
  refine ⟨hub,?_,?_,?_,?_,?_⟩
  · intro eq
    rw [r] at eq
    have k1 := congrArg Prod.fst eq
    have k2 := congrArg Prod.snd eq
    revert k1 k2
    cases (run s (t+2)).dir <;> simp [move] <;> omega
  · intro eq
    rw [u] at eq
    have k1 := congrArg Prod.fst eq
    have k2 := congrArg Prod.snd eq
    revert k1 k2
    cases (run s (t+2)).dir <;> simp [move,Direction.left] <;> omega
  · intro eq
    rw [z] at eq
    have k1 := congrArg Prod.fst eq
    have k2 := congrArg Prod.snd eq
    revert k1 k2
    cases (run s (t+2)).dir <;> simp [move,Direction.left] <;> omega
  · intro q
    rw [z,black q,next s t]
    cases (run s (t+1)).dir <;> simp [move,Direction.left] <;> omega
  intro q
  rw [next s (t+13),hub,black q,f',r]
  cases (run s (t+2)).dir <;> rfl

end LangtonsAnt.Basin.Cistern
