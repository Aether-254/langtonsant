import StripFivePass
import StripFourBound

/-!
# Five columns: interpreting two consecutive moves on a single row
-/

namespace LangtonsAnt.StripFive
open StripFour (cross north heading_step moves_horizontally)

def Row.read (X Y : Int) (s : State) : Row :=
  ⟨s.board (X,Y),s.board (X+1,Y),s.board (X+2,Y),s.board (X+3,Y),s.board (X+4,Y)⟩

def label (X x : Int) : Slot :=
  if x=X then .c0 else if x=X+1 then .c1 else if x=X+2 then .c2
  else if x=X+3 then .c3 else .c4

def phase (X Y : Int) (s : State) : Bool := decide ((axisParity s-X-Y)%2=1)

def place (X Y : Int) (s : State) : Place :=
  if s.pos.2<Y then .below else if Y<s.pos.2 then .above
  else .here (north s.dir) (label X s.pos.1)

def word (X Y : Int) (s : State) : Nat → List Slot
  | 0 => []
  | n+1 =>
    let w := word X Y (step s) n
    if cross Y s.pos.2 (step s).pos.2 then label X s.pos.1 :: w else w

/-- n counts transitions. Both endpoints must be in the strip. -/
def Band (X : Int) (s : State) (n : Nat) : Prop :=
  ∀ i, i≤n → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+4

variable {X Y : Int} {s : State} {n : Nat}

theorem Band.start (h : Band X s n) : X ≤ s.pos.1 ∧ s.pos.1 ≤ X+4 :=
  h 0 (by omega)

theorem Band.tail (h : Band X s (n+1)) : Band X (step s) n := by
  intro i hi
  have he := h (1+i) (by omega)
  rw [run_add] at he
  exact he

theorem phase_step (X Y : Int) (s : State) : phase X Y (step s) = phase X Y s := by
  rw [phase,axisParity_step,phase]

theorem row_away (h : s.pos.2≠Y) : Row.read X Y (step s) = Row.read X Y s := by
  have he (x : Int) : (x,Y)≠s.pos := by
    intro hp
    exact h (congrArg Prod.snd hp.symm)
  simp only [Row.read,step,flip_other _ (he _)]

private theorem label_mem {x : Int} (hx : X≤x ∧ x≤X+4) :
    label X x ∈ ports (decide ((x-X)%2=1)) := by
  unfold label ports
  repeat' first | split | simp_all | omega

theorem incoming (hx : X≤s.pos.1 ∧ s.pos.1≤X+4)
    (hy : s.pos.2=Y) (hd : s.dir.horizontal=false) :
    label X s.pos.1 ∈ ports (phase X Y s) := by
  have he : phase X Y s = decide ((s.pos.1-X)%2=1) := by
    simp [phase,axisParity,weight,hd,hy]
    omega
  rw [he]
  exact label_mem hx

theorem outgoing (hx : X≤s.pos.1 ∧ s.pos.1≤X+4)
    (hy : s.pos.2=Y) (hd : s.dir.horizontal=true) :
    label X s.pos.1 ∈ ports (!phase X Y s) := by
  have he : (!phase X Y s) = decide ((s.pos.1-X)%2=1) := by
    apply Bool.eq_iff_iff.mpr
    simp [phase,axisParity,weight,hd,hy]
    omega
  rw [he]
  exact label_mem hx

set_option maxHeartbeats 2500000 in
theorem row_move (hx : X≤s.pos.1 ∧ s.pos.1≤X+4)
    (he : X≤(step s).pos.1 ∧ (step s).pos.1≤X+4)
    (hy : s.pos.2=Y) (hd : s.dir.horizontal=false) :
    ∃ z : Hop, (Row.read X Y s).hop (north s.dir) (label X s.pos.1) = some z ∧
      Row.read X Y (step (step s)) = z.row ∧
      label X (step s).pos.1 = z.col ∧ z.col ∈ ports (!phase X Y s) ∧
      (step (step s)).pos.2 = if z.up then Y+1 else Y-1 := by
  have hcol := outgoing he ((moves_horizontally hd).trans hy) (by rw [heading_step,hd]; rfl)
  rw [phase_step] at hcol
  refine ⟨⟨Row.read X Y (step (step s)),decide ((step (step s)).pos.2=Y+1),
    label X (step s).pos.1⟩,?_,rfl,rfl,hcol,?_⟩
  case refine_2 =>
    have h := StripFour.move_y (step s)
    have hd' : (step s).dir.horizontal=true := by rw [heading_step,hd]; rfl
    have hmove (t : State) (ht : t.dir.horizontal=true) :
        (step t).pos.2≠t.pos.2 := by
      cases hh : t.dir <;> cases hc : t.board t.pos <;>
        simp [step,hh,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at ht ⊢ <;> omega
    have hv := hmove _ hd'
    have hm := moves_horizontally hd
    simp only [decide_eq_true_eq]
    split <;> omega
  have hp : s.pos=(X,Y) ∨ s.pos=(X+1,Y) ∨ s.pos=(X+2,Y) ∨ s.pos=(X+3,Y) ∨ s.pos=(X+4,Y) := by
    simp only [Prod.ext_iff]
    omega
  have hh : s.dir=.north ∨ s.dir=.south := by
    cases hs : s.dir <;> simp [hs,Direction.horizontal] at hd ⊢
  have ne01 : X≠X+1 := by omega
  have ne02 : X≠X+2 := by omega
  have ne03 : X≠X+3 := by omega
  have ne04 : X≠X+4 := by omega
  have ne12 : X+1≠X+2 := by omega
  have ne13 : X+1≠X+3 := by omega
  have ne14 : X+1≠X+4 := by omega
  have ne23 : X+2≠X+3 := by omega
  have ne24 : X+2≠X+4 := by omega
  have ne34 : X+3≠X+4 := by omega
  have a11 : X+1+1=X+2 := by omega
  have a21 : X+2+1=X+3 := by omega
  have a31 : X+3+1=X+4 := by omega
  have a10 : X+1-1=X := by omega
  have a20 : X+2-1=X+1 := by omega
  have a30 : X+3-1=X+2 := by omega
  have a40 : X+4-1=X+3 := by omega
  have ay : Y-1≠Y+1 := by omega
  cases h₀ : s.board s.pos <;>
    cases h₁ : s.board (s.pos.1-1,Y) <;> cases h₂ : s.board (s.pos.1+1,Y) <;>
    rcases hp with hp|hp|hp|hp|hp <;>
    simp only [hp,a11,a21,a31,a10,a20,a30,a40] at h₀ h₁ h₂ <;>
    rcases hh with hh|hh <;>
      simp [Row.read,Row.hop,north,label,step,move,turn,Direction.left,Direction.right,
        LangtonsAnt.flip,hp,hh,ne01,Ne.symm ne01,ne02,Ne.symm ne02,ne03,Ne.symm ne03,
        ne04,Ne.symm ne04,ne12,Ne.symm ne12,ne13,Ne.symm ne13,ne14,Ne.symm ne14,
        ne23,Ne.symm ne23,ne24,Ne.symm ne24,ne34,Ne.symm ne34,
        a11,a21,a31,a10,a20,a30,a40,ay,h₀,h₁,h₂] at he ⊢ <;> omega

end LangtonsAnt.StripFive
