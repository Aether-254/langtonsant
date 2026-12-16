import RibbonSurvey

/-!
# Rotating an enclosed blank orbit around a terminal square
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- Equal horizontal and vertical historical spans, without requiring
the bottom left corner to be at the origin. -/
def Survey.square (f : Survey) := f .east+f .west=f .north+f .south

/-- The translation following the clockwise quarter turn that preserves
the given square. Its center may be half-integral. -/
def Survey.pivot (f : Survey) : Point := (f .east-f .north,f .north-f .west)

def spin (v : Point) (s : State) := translate v (rotateState .east s)

theorem spin_direction (s : State) (v : Point) (t : Nat) :
    (run (spin v s) t).dir=(run s t).dir.right := by
  rw [spin,translate_run,rotate_run];rfl

private theorem spin_along (s : State) (v : Point) (q : Direction) (t : Nat) :
    along q (run (spin v s) t).pos=along q.left (run s t).pos+along q v := by
  rw [spin,translate_run,rotate_run]
  cases q <;> simp only [translate,rotateState,rotatePoint,addPoint,Direction.left,along] <;> omega

theorem spin_front (s : State) (a b c d : Int) (v : Point) (q : Direction) (t : Nat) :
    front (spin v s) (c+v.1) (d+v.1) (v.2-b) (v.2-a) q t =
    front s a b c d q.left t + along q v := by
  induction t with
  | zero =>
    unfold front
    rw [edge,edge,spin_along]
    cases q <;> simp only [Direction.left,along] <;> omega
  | succ t ih =>
    rw [front_step,front_step,ih,spin_along]
    omega

theorem spin_record (s : State) (a b c d : Int) (v : Point) :
    record (spin v s) (c+v.1) (d+v.1) (v.2-b) (v.2-a)=record s a b c d := by
  funext t
  rw [Bool.eq_iff_iff,mark,mark]
  constructor
  · rintro ⟨q,hq⟩
    rw [spin_front,spin_along] at hq
    exact ⟨q.left,by omega⟩
  rintro ⟨q,hq⟩
  refine ⟨q.right,?_⟩
  rw [spin_front,spin_along,show q.right.left=q by cases q <;> rfl]
  omega

private theorem pivot_eq {f : Survey} (hh : f.square) (q : Direction) :
    f q.left+along q f.pivot=f q := by
  unfold Survey.square at hh
  cases q <;> simp only [Survey.pivot,Direction.left,along] <;> omega

/-- An entirely white initial board with the head inside its initial
rectangle, a specified untagged record tape, a specified historical
rectangle at T and the given heading at T. -/
def WitnessAt (T : Nat) (f : Survey) (w : Nat → Bool) (q : Direction) : Prop :=
  ∃ (s : State) (a b c d : Int),
    (∀ p, s.board p=false) ∧ (a≤s.pos.1 ∧ s.pos.1≤b ∧ c≤s.pos.2 ∧ s.pos.2≤d) ∧
    record s a b c d=w ∧ survey s a b c d T=f ∧ (run s T).dir=q

variable {T : Nat} {f : Survey} {w : Nat → Bool} {q : Direction}

theorem WitnessAt.spin (h : WitnessAt T f w q) (hf : f.square) :
    WitnessAt T f w q.right := by
  obtain ⟨s,a,b,c,d,hb,hi,hr,hf',hd⟩ := h
  let v := f.pivot
  refine ⟨Ribbon.spin v s,c+v.1,d+v.1,v.2-b,v.2-a,
    fun _ => hb _,?_,(spin_record _ _ _ _ _ _).trans hr,?_,(spin_direction _ _ _).trans
      (congrArg Direction.right hd)⟩
  · simp only [Ribbon.spin,translate,rotateState,rotatePoint,addPoint]
    omega
  funext r
  rw [survey,spin_front]
  change survey s a b c d T r.left+along r v=f r
  rw [hf']
  exact pivot_eq hf r

theorem WitnessAt.all (h : WitnessAt T f w q) (hf : f.square) :
    ∀ r, WitnessAt T f w r := by
  have h₁ := h.spin hf
  have h₂ := h₁.spin hf
  have h₃ := h₂.spin hf
  intro r
  cases q <;> cases r <;> first | exact h | exact h₁ | exact h₂ | exact h₃

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.spin_direction
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.spin_front
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.spin_record
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WitnessAt.spin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WitnessAt.all
