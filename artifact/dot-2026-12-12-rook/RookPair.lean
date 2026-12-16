import LangtonsAnt

/-!
# The two most recent colors behind a first east exit

Let the first east exit be the first hit of x=X, with the starting
position at x≤X−2. The previous two reads are on x=X−1. After
the exit these leave an adjacent white-below-black pair: either
the sites at offsets −1,0 or those at 0,+1 relative to the exit row.
This local implication requires no support, whiteness or strip bound.
-/
namespace LangtonsAnt.Pigment.Rook
set_option maxHeartbeats 900000
variable {s : State} {t : Nat} {X : Int}

def rear (p : Point) (h : Int) : Point := (p.1-1,p.2+h)

def Pair (s : State) : Prop :=
  (s.board (rear s.pos (-1))=false ∧ s.board (rear s.pos 0)=true) ∨
  (s.board (rear s.pos 0)=false ∧ s.board (rear s.pos 1)=true)

theorem back (s : State) : (step s).pos=move s.pos (step s).dir := rfl

theorem step_east {s : State} (h : (step s).dir=.east) :
    (step s).pos=(s.pos.1+1,s.pos.2) := by rw [back,h];rfl

theorem east_last (a : (step s).pos.1=X) (b : s.pos.1<X) :
    (step s).dir=.east := by
  rw [back] at a
  cases d : (step s).dir <;> rw [d] at a <;> simp only [move] at a <;> first | rfl | omega

theorem penultimate (a : (step (step s)).dir=.east) :
    (step s).pos.1=s.pos.1 := by
  change turn _ (step s).dir=.east at a
  rw [back]
  cases h : (step s).dir <;> rw [h] at a <;>
    cases c : (step s).board (step s).pos <;> simp [turn,c,Direction.right,Direction.left] at a <;>
    rfl

theorem pair_local (a : (step (step s)).dir=.east) (h : s.dir≠.west) :
    Pair (step (step s)) := by
  have a' : turn ((step s).board (step s).pos)
      (turn (s.board s.pos) s.dir)=.east := a
  have o :
      (s.board s.pos=true ∧ (step s).board (step s).pos=false ∧ (step s).dir=.north) ∨
      (s.board s.pos=false ∧ (step s).board (step s).pos=true ∧ (step s).dir=.south) := by
    change (_ ∧ _ ∧ turn (s.board s.pos) s.dir=.north) ∨
      (_ ∧ _ ∧ turn (s.board s.pos) s.dir=.south)
    cases d : s.dir <;> cases b : s.board s.pos <;>
      cases c : (step s).board (step s).pos <;>
      simp only [b,c,d] at a' h <;> first | contradiction | exact .inl ⟨rfl,rfl,rfl⟩ |
        exact .inr ⟨rfl,rfl,rfl⟩
  have z := step_east a
  have still (b : s.pos≠(step s).pos) :
      (step (step s)).board s.pos= !(s.board s.pos) := by
    change flip (step s).board (step s).pos s.pos=_
    rw [flip_other _ b]
    exact flip_same ..
  have recent : (step (step s)).board (step s).pos= !((step s).board (step s).pos) :=
    flip_same ..
  have p : rear (step (step s)).pos 0=(step s).pos := by
    rw [z]
    apply Prod.ext <;> simp only [rear] <;> omega
  rcases o with ⟨b,c,d⟩|⟨b,c,d⟩
  · have q := back s
    rw [d] at q
    have e : s.pos≠(step s).pos := by
      rw [q]
      intro k; have m := congrArg Prod.snd k; simp only [move] at m;omega
    have u : rear (step (step s)).pos (-1)=s.pos := by
      rw [z,q]
      apply Prod.ext <;> simp only [rear,move] <;> omega
    left
    rw [u,p,still e,recent,b,c]
    exact ⟨rfl,rfl⟩
  have q := back s
  rw [d] at q
  have e : s.pos≠(step s).pos := by
    rw [q]
    intro k; have m := congrArg Prod.snd k; simp only [move] at m; omega
  have u : rear (step (step s)).pos 1=s.pos := by
    rw [z,q]
    apply Prod.ext <;> simp only [rear,move] <;> omega
  right
  rw [u,p,still e,recent,b,c]
  exact ⟨rfl,rfl⟩

theorem forced (h : s.pos.1≤X-2)
    (a : (run s t).pos.1=X) (b : ∀ j<t, (run s j).pos.1<X) :
    (run s t).dir=.east ∧ Pair (run s t) := by
  cases t with
  | zero => rw [run_zero] at a;omega
  | succ i =>
    rw [run_succ] at a ⊢
    have d := east_last a (b i (by omega))
    refine ⟨d,?_⟩
    rw [step_east d] at a
    simp only at a
    cases i with
    | zero => rw [run_zero] at a;omega
    | succ j =>
      rw [run_succ] at a d ⊢
      rw [penultimate d] at a
      apply pair_local d
      intro west
      cases j with
      | zero => rw [run_zero] at a;omega
      | succ j =>
        have p := b j (by omega)
        rw [run_succ] at west a
        rw [back (run s j),west] at a
        simp only [move] at a
        omega

#print axioms east_last
#print axioms penultimate
#print axioms pair_local
#print axioms forced
end LangtonsAnt.Pigment.Rook
