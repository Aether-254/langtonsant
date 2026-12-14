import RootUniform

/-!
# Online completion of a board and an admissible return distance

Branch on a site's color only when it is first queried; a completion of
a child restores to a completion of its parent. The alternating coordinate
axes give a lower bound on steps before the next query at the origin.
-/

namespace LangtonsAnt.RangePower.Root

structure Partial where
  board : Point → Option Bool
  pos : Point
  dir : Direction

def Partial.Extends (x : Partial) (s : State) : Prop :=
  x.pos=s.pos ∧ x.dir=s.dir ∧ ∀ z b, x.board z=some b → s.board z=b

def Allowed (o : Option Bool) (b : Bool) := o=none ∨ o=some b

def Partial.advance (x : Partial) (b : Bool) : Partial :=
  let d := turn b x.dir
  ⟨fun z => if z=x.pos then some (!b) else x.board z,move x.pos d,d⟩

variable {x : Partial} {s t : State} {b : Bool}

theorem Partial.completion (x : Partial) : ∃ s, x.Extends s := by
  refine ⟨⟨fun z => (x.board z).getD false,x.pos,x.dir⟩,rfl,rfl,?_⟩
  intro z b hb
  simp only [hb,Option.getD_some]

theorem Partial.Extends.forward (h : x.Extends s) :
    Allowed (x.board x.pos) (s.board s.pos) ∧
      (x.advance (s.board s.pos)).Extends (step s) := by
  obtain ⟨hp,hd,hb⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · cases he : x.board x.pos with
    | none => exact Or.inl rfl
    | some b =>
      have hu := hb _ _ he
      rw [hp] at hu
      exact Or.inr (by rw [hu])
  · simp only [advance,step,hp,hd]
  · simp only [advance,step,hd]
  · intro z b he
    by_cases hz : z=s.pos
    · subst z
      simp [advance,hp] at he
      simpa [step] using he
    · simp [advance,hp,hz] at he
      simpa [step,hz] using hb z b he

theorem Partial.restore (ha : Allowed (x.board x.pos) b)
    (h : (x.advance b).Extends t) :
    ∃ s, x.Extends s ∧ s.board s.pos=b ∧ step s=t := by
  obtain ⟨hp,hd,hb⟩ := h
  let u : Board := fun z => if z=x.pos then b else t.board z
  have hu : u x.pos=b := by simp [u]
  have he : flip u x.pos=t.board := by
    funext z
    by_cases hz : z=x.pos
    · subst z
      rw [flip_same,hu]
      exact (hb _ _ (by simp [advance])).symm
    · simp [hz,u]
  refine ⟨⟨u,x.pos,x.dir⟩,⟨rfl,rfl,?_⟩,hu,?_⟩
  · intro z a hz
    by_cases hn : z=x.pos
    · subst z
      change u x.pos=a
      rw [hu]
      rcases ha with ha | ha <;> simp [ha] at hz
      exact hz
    · change u z=a
      simp only [u,hn,↓reduceIte]
      exact hb _ _ (by simp [advance,hn,hz])
  · change move x.pos (turn b x.dir) = t.pos at hp
    change turn b x.dir = t.dir at hd
    rw [hd] at hp
    simp only [step,hu,he,hp,hd]

def tick (p : Point) : Nat := if p=O then 1 else 0

def dist (p : Point) (d : Direction) : Nat :=
  max (2*p.1.natAbs - if d.horizontal then 0 else 1)
      (2*p.2.natAbs - if d.horizontal then 1 else 0)

theorem dist_step (s : State) :
    dist s.pos s.dir ≤ dist (step s).pos (step s).dir + 1 := by
  obtain ⟨board,pos,dir⟩ := s
  cases dir <;> cases hb : board pos <;>
    simp [dist,step,hb,turn,Direction.left,Direction.right,move,Direction.horizontal] <;> omega

theorem split_one (s : State) (n : Nat) :
    visits s (n+1) O = tick s.pos + visits (step s) n O := by
  rw [Nat.add_comm n 1,split]
  have he : visits s 1 O = tick s.pos := by
    by_cases h : s.pos=O <;> simp [visits,DiagonalStrip.visitTimes,List.range_succ,tick,h]
  rw [he]
  rfl

theorem distance_free {k : Nat} (h : k ≤ dist s.pos s.dir) : visits s k O = 0 := by
  induction k generalizing s with
  | zero => simp [visits,DiagonalStrip.visitTimes]
  | succ k ih =>
    have hn : s.pos ≠ O := by
      intro he
      simp [dist,he,O] at h
    rw [split_one,ih (by have := dist_step s;omega)]
    simp [tick,hn]

end LangtonsAnt.RangePower.Root
