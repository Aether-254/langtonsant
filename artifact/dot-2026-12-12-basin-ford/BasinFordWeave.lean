import BasinFordColors

/-!
# An infinite-board construction with exactly two sites per column

The bit at column k chooses a north or south move. Place exactly
one black site there, either at the entrance or at its southern
neighbor. The next move is always east. No periodicity of the
choice sequence is required for these dynamics.
-/
namespace LangtonsAnt.Basin.Ford.Weave

def level (b : Nat → Bool) : Nat → Int
  | 0 => 0
  | k+1 => level b k + (if b k then 1 else -1)

def dot (b : Nat → Bool) (k : Nat) := if b k then level b k else level b k-1

def ink (b : Nat → Bool) (p : Point) :=
  decide (0≤p.1 ∧ p.2=dot b p.1.toNat)

def seed (b : Nat → Bool) : State := ⟨ink b,(0,0),.east⟩

structure Entry (b : Nat → Bool) (k : Nat) (s : State) : Prop where
  pos : s.pos=((k:Int),level b k)
  heading : s.dir=.east
  clear : ∀ p : Point, k≤p.1 → s.board p=ink b p

variable {b : Nat → Bool} {s : State} {k : Nat}

theorem marker (b : Nat → Bool) (k : Nat) : ink b (k,dot b k)=true := by
  simp [ink]

theorem Entry.first (e : Entry b k s) : s.board s.pos=b k := by
  rw [e.pos,e.clear _ (by simp)]
  cases h : b k <;> simp [ink,dot,h] <;> omega

theorem Entry.vertical (e : Entry b k s) :
    (step s).pos=((k:Int),level b (k+1)) ∧ (step s).dir=turn (b k) .east := by
  simp only [step,e.first,e.heading]
  rw [e.pos,level]
  cases b k <;> simp [move,turn,Direction.left,Direction.right] <;> omega

theorem Entry.next_ink (e : Entry b k s) : (step s).board (step s).pos=(!b k) := by
  have hd : level b (k+1)≠level b k := by rw [level];split <;> omega
  change LangtonsAnt.flip s.board s.pos (step s).pos=_
  rw [e.vertical.1,e.pos,flip_other _ (by simp [hd]),e.clear _ (by simp)]
  cases h : b k <;> simp [ink,dot,level,h] <;> omega

theorem Entry.next (e : Entry b k s) : Entry b (k+1) (step (step s)) := by
  have hd : (step (step s)).dir=.east := by
    change turn ((step s).board (step s).pos) (step s).dir=.east
    rw [e.vertical.2,e.next_ink]
    cases b k <;> rfl
  refine ⟨?_,hd,?_⟩
  · change move (step s).pos (step (step s)).dir=_
    rw [hd,e.vertical.1,move];rfl
  · intro p hp
    have hv : p≠(step s).pos := by rw [e.vertical.1];intro h;rw [h] at hp;dsimp at hp;omega
    have hw : p≠s.pos := by rw [e.pos];intro h;rw [h] at hp;dsimp at hp;omega
    change LangtonsAnt.flip (LangtonsAnt.flip s.board s.pos) (step s).pos p=_
    rw [flip_other _ hv,flip_other _ hw,e.clear _ (by omega)]

theorem entry (b : Nat → Bool) (k : Nat) : Entry b k (run (seed b) (2*k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,run_succ,run_succ]
    exact ih.next

theorem odd (b : Nat → Bool) (k : Nat) :
    (run (seed b) (2*k+1)).pos=((k:Int),level b (k+1)) ∧
      (run (seed b) (2*k+1)).dir=turn (b k) .east :=
  (entry b k).vertical

theorem colors (b : Nat → Bool) (k : Nat) :
    readColor (seed b) (2*k)=b k ∧ readColor (seed b) (2*k+1)=(!b k) :=
  ⟨(entry b k).first,(entry b k).next_ink⟩

end LangtonsAnt.Basin.Ford.Weave
