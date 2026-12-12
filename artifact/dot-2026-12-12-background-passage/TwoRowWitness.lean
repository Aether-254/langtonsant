import FourPeriodic
import RecordThirty

namespace LangtonsAnt.FinitePassage

def twoRowBoard (p : Point) : Bool := decide (p.2 = -1)

def twoRowSeed : State := ⟨twoRowBoard,(0,0),.north⟩

theorem twoRow_infinite_line (x : Int) : twoRowSeed.board (x,-1)=true := rfl

theorem twoRow_period_four : ∃ t≤1, HighwayFrom twoRowSeed t 4 (2,0) := by
  have hb : EastExcursionReplay.Boards 0 (frame 1 1 twoRowSeed).board (frame 3 3 twoRowSeed).board := by
    intro p hp
    rfl
  have hn : 3≤(run twoRowSeed 5).pos.1 := by decide +kernel
  have hk : key 1 1 twoRowSeed 5=key 3 3 twoRowSeed 5 := by decide +kernel
  obtain ⟨t,P,hP,ht,h,_⟩ := finite_background_passage (H:=1) (J:=3)
    (by decide : twoRowSeed.pos.1<1) (by decide) hb hn hk
  have hper := h.x_clock
  change ((4:Int)-(P:Int))%4=0 at hper
  have h₄ : P=4 := by omega
  subst P
  exact ⟨t,by omega,h⟩

private theorem twoRow_prefix (i : Fin 6) :
    -1≤(run twoRowSeed i.val).pos.2 ∧ (run twoRowSeed i.val).pos.2≤0 := by
  have hx : ∀ j : Fin 6, -1≤(run twoRowSeed j.val).pos.2 ∧ (run twoRowSeed j.val).pos.2≤0 := by
    decide +kernel
  exact hx i

theorem twoRow_forever : ∀ n, -1≤(run twoRowSeed n).pos.2 ∧ (run twoRowSeed n).pos.2≤0 := by
  intro n
  obtain ⟨t,ht,h⟩ := twoRow_period_four
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<6
    · exact twoRow_prefix ⟨n,hn⟩
    · have hv := congrArg Prod.snd (h (n-4) (by omega)).1
      change (run twoRowSeed (n-4+4)).pos.2=(run twoRowSeed (n-4)).pos.2+0 at hv
      rw [show n-4+4=n by omega,Int.add_zero] at hv
      rw [hv]
      exact ih (n-4) (by omega)

#print axioms twoRow_period_four
#print axioms twoRow_forever

def checkerSeed : State :=
  ⟨fun p => decide ((p.1+p.2)%2=1),(0,0),.north⟩

/-- The finite-support hypothesis really matters: an infinite checkerboard
starts an eventually translating staircase with period two. -/
theorem checker_period_two : ∃ t≤1, HighwayFrom checkerSeed t 2 (1,1) := by
  have hb : EastExcursionReplay.Boards 0 (frame 1 1 checkerSeed).board (frame 2 3 checkerSeed).board := by
    intro p hp
    change decide (((p.1-(-1))+(p.2-(1-1)))%2=1) =
      decide (((p.1-(-2))+(p.2-(2-3)))%2=1)
    rw [show ((p.1-(-1))+(p.2-(1-1)))%2=((p.1-(-2))+(p.2-(2-3)))%2 by omega]
  have hn : 2≤(run checkerSeed 3).pos.1 := by decide +kernel
  have hk : key 1 1 checkerSeed 3=key 2 3 checkerSeed 3 := by decide +kernel
  obtain ⟨t,P,hP,ht,h,_⟩ := finite_background_passage (H:=1) (J:=3)
    (by decide : checkerSeed.pos.1<1) (by decide) hb hn hk
  have hper := h.x_clock
  change ((2:Int)-(P:Int))%4=0 at hper
  have h₂ : P=2 := by omega
  subst P
  exact ⟨t,by omega,h⟩

theorem minimum_period_arbitrary_board {s : State} {T P : Nat} {v : Point}
    (hp : 0<P) (h : HighwayFrom s T P v) : 2≤P := by
  have hc := h.x_clock
  omega

#print axioms checker_period_two
#print axioms minimum_period_arbitrary_board

end LangtonsAnt.FinitePassage
