import StripFourPass
import StripMark

/-!
# Four-column strip: actual row passages
-/

namespace LangtonsAnt.StripFour

def Row.read (X Y : Int) (s : State) : Row :=
  ⟨s.board (X,Y),s.board (X+1,Y),s.board (X+2,Y),s.board (X+3,Y)⟩

def label (X x : Int) : Bool := decide (X+2≤x)

def north : Direction → Bool
  | .north => true
  | _ => false

def place (X Y : Int) (s : State) : Place :=
  if s.pos.2<Y then .below else if Y<s.pos.2 then .above
  else .here (north s.dir) (label X s.pos.1)

def cross (Y y z : Int) : Prop := y<Y ∧ Y≤z ∨ z<Y ∧ Y≤y

instance (Y y z : Int) : Decidable (cross Y y z) := by unfold cross; infer_instance

def word (X Y : Int) (s : State) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let w := word X Y (step s) n
    if cross Y s.pos.2 (step s).pos.2 then label X s.pos.1 :: w else w

/-- Here n counts transitions, so the endpoints are both included. -/
def Band (X : Int) (s : State) (n : Nat) : Prop :=
  ∀ i, i≤n → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+3

variable {X Y : Int} {s : State} {n : Nat}

theorem Band.start (h : Band X s n) : X ≤ s.pos.1 ∧ s.pos.1 ≤ X+3 :=
  h 0 (by omega)

theorem Band.tail (h : Band X s (n+1)) : Band X (step s) n := by
  intro i hi
  have he := h (1+i) (by omega)
  rw [run_add] at he
  exact he

theorem move_y (s : State) :
    ((step s).pos.2=s.pos.2+1 ∧ (step s).dir=.north ∧ (step s).pos.1=s.pos.1) ∨
    ((step s).pos.2=s.pos.2-1 ∧ (step s).dir=.south ∧ (step s).pos.1=s.pos.1) ∨
    (step s).pos.2=s.pos.2 := by
  simp only [step]
  cases turn (s.board s.pos) s.dir <;> simp [move]

theorem moves_horizontally (hv : s.dir.horizontal=false) : (step s).pos.2=s.pos.2 := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,hd,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hv ⊢

theorem row_away (h : s.pos.2≠Y) : Row.read X Y (step s) = Row.read X Y s := by
  have he (x : Int) : (x,Y)≠s.pos := by
    intro hp
    exact h (congrArg Prod.snd hp.symm)
  simp only [Row.read,step,flip_other _ (he _)]

set_option maxHeartbeats 3000000 in
theorem row_move (hx : X≤s.pos.1 ∧ s.pos.1≤X+3)
    (he : X≤(step s).pos.1 ∧ (step s).pos.1≤X+3)
    (hy : s.pos.2=Y) (hd : s.dir.horizontal=false) (ha : axisParity s = (X+Y)%2) :
    let r := Row.read X Y s
    let d := north s.dir
    let x := label X s.pos.1
    r.legal d x = true ∧ Row.read X Y (step (step s))=r.next d x ∧
      label X (step s).pos.1=r.edge d x ∧
      (step (step s)).pos.2 = if r.out d x then Y+1 else Y-1 := by
  simp only [axisParity,weight,hd,Bool.false_eq_true,↓reduceIte] at ha
  have hp : s.pos=(X,Y) ∨ s.pos=(X+2,Y) := by
    rw [Prod.ext_iff,Prod.ext_iff]
    omega
  have e₀ : X+2+1=X+3 := by omega
  have e₁ : X+2-1=X+1 := by omega
  have e₂ : ¬X+2≤X := by omega
  have e₃ : ¬X+2≤X+1 := by omega
  have e₄ : X+2≤X+3 := by omega
  have i₁ : X+1≠X := by omega
  have i₂ : X+2≠X := by omega
  have i₃ : X+3≠X := by omega
  have i₄ : X+1≠X+2 := by omega
  have i₅ : X+1≠X+3 := by omega
  have i₆ : X+2≠X+3 := by omega
  rcases hp with hp|hp <;> cases hh : s.dir <;>
    simp only [hh,Direction.horizontal] at hd <;> try contradiction
  all_goals
    cases hc₀ : s.board (X,Y) <;> cases hc₁ : s.board (X+1,Y) <;>
      cases hc₂ : s.board (X+2,Y) <;> cases hc₃ : s.board (X+3,Y) <;>
      simp [Row.read,north,label,Row.legal,Row.edge,Row.right,Row.out,Row.next,
        step,move,turn,Direction.left,Direction.right,LangtonsAnt.flip,
        hp,hh,e₀,e₁,e₂,e₃,e₄,i₁,i₂,i₃,i₄,i₅,i₆,Ne.symm i₁,Ne.symm i₂,Ne.symm i₃,
        Ne.symm i₄,Ne.symm i₅,Ne.symm i₆,hc₀,hc₁,hc₂,hc₃] at he ⊢ <;> omega

end LangtonsAnt.StripFour
