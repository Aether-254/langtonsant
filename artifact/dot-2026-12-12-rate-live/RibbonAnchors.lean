import RibbonLive

/-!
# Anchoring the same absolute square at any delay in a finite range
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- The signed surveys of [0,R] × [0,R]. -/
def Survey.anchor (R : Int) : Survey
  | .east | .north => R
  | .west | .south => 0

theorem Survey.anchor_square (R : Int) : (anchor R).square := by rfl

variable {T : Nat} {f : Survey} {w : Nat → Bool} {q : Direction}

/-- A translated clockwise quarter turn puts the lower corner at (0,0). -/
theorem WitnessAt.anchor (h : WitnessAt T f w q) (hf : f.square) :
    ∀ r, WitnessAt T (Survey.anchor (f .east+f .west)) w r := by
  obtain ⟨s,a,b,c,d,hb,hi,hr,he,hd⟩ := h
  let v : Point := (f .south,f .east)
  apply WitnessAt.all (q:=q.right) _ (Survey.anchor_square _)
  refine ⟨Ribbon.spin v s,c+v.1,d+v.1,v.2-b,v.2-a,
    fun _ => hb _,?_,(spin_record _ _ _ _ _ _).trans hr,?_,(spin_direction _ _ _).trans
      (congrArg Direction.right hd)⟩
  · simp only [Ribbon.spin,translate,rotateState,rotatePoint,addPoint]
    omega
  funext r
  rw [survey,spin_front]
  change survey s a b c d T r.left+along r v=_
  rw [he]
  unfold Survey.square at hf
  cases r <;> simp only [Survey.anchor,v,Direction.left,along] <;> omega

private theorem fixed_edge (x : Nat → Int) (b : Int) (t : Nat)
    (h : ∀ i≤t, x i≤b) : edge x b t=b := by
  induction t with
  | zero => have := h 0 (by omega);rw [edge];omega
  | succ t ih =>
    have := h (t+1) (by omega)
    rw [edge,ih (fun i hi => h i (by omega))]
    omega

/-- Over any bounded family of target times a *single* side length R
can be chosen. At each time the north and east padding may differ. -/
theorem common_span (s : State) (M : Nat) :
    ∃ R : Int, ∀ n≤M, ∃ b d : Int, 0≤b ∧ 0≤d ∧
      front s 0 0 0 0 .east M≤b ∧ front s 0 0 0 0 .north M≤d ∧
      let f := survey s 0 b 0 d n
      f.square ∧ f .east+f .west=R := by
  let f := survey s 0 0 0 0 M
  let R := max (f .east+f .west) (f .north+f .south)
  refine ⟨R,?_⟩
  intro n hn
  let w := front s 0 0 0 0 .west n
  let z := front s 0 0 0 0 .south n
  have hw : w≤f .west := front_mono _ _ _ _ _ _ hn
  have hz : z≤f .south := front_mono _ _ _ _ _ _ hn
  have hx : f .east≤R-w := by unfold R;omega
  have hy : f .north≤R-z := by unfold R;omega
  have he : 0≤f .east := edge_initial _ _ _
  have hq : 0≤f .north := edge_initial _ _ _
  refine ⟨R-w,R-z,by omega,by omega,hx,hy,?_⟩
  have xe : front s 0 (R-w) 0 (R-z) .east n=R-w := by
    apply fixed_edge (fun i => along .east (run s i).pos) (R-w)
    intro i hi
    exact Int.le_trans (front_head s 0 0 0 0 .east i)
      (Int.le_trans (front_mono _ _ _ _ _ _ (Nat.le_trans hi hn)) hx)
  have yn : front s 0 (R-w) 0 (R-z) .north n=R-z := by
    apply fixed_edge (fun i => along .north (run s i).pos) (R-z)
    intro i hi
    exact Int.le_trans (front_head s 0 0 0 0 .north i)
      (Int.le_trans (front_mono _ _ _ _ _ _ (Nat.le_trans hi hn)) hy)
  have xw : front s 0 (R-w) 0 (R-z) .west n=w := rfl
  have ys : front s 0 (R-w) 0 (R-z) .south n=z := rfl
  dsimp only [Survey.square,survey]
  rw [xe,yn,xw,ys]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.anchor_square
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WitnessAt.anchor
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.common_span
