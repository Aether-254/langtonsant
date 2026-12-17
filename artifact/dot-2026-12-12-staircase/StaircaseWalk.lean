import StaircaseFresh

/-!
# An exact local receipt for the east-then-south staircase

The same prefix induction works in both directions.
A supplied receipt forces the path; a maximal run with
the given heading forces every receipt bit.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

def Frame (s : State) (k : Nat) :=
  (run s (2*k)).pos=atEven s.pos k ∧
  (run s (2*k)).dir=if k=0 then .north else .south

def Clue (s : State) (k : Nat) :=
  s.board (atEven s.pos k)=decide (k≠0) ∧ s.board (atOdd s.pos k)=false

def Receipt (s : State) (r : Nat) :=
  s.dir=.north ∧ ∀ k<r, Clue s k

def OddFrame (s : State) (k : Nat) :=
  (run s (2*k+1)).pos=atOdd s.pos k ∧ (run s (2*k+1)).dir=.east

theorem even_level (p : Point) (k : Nat) :
    level (atEven p k)=level p+((2*k:Nat):Int) := by
  unfold atEven level
  simp only
  omega

theorem odd_level (p : Point) (k : Nat) :
    level (atOdd p k)=level p+((2*k+1:Nat):Int) := by
  unfold atOdd level
  simp only
  omega

theorem even_bit (g : Frame s k) (a : Clue s k ∨ Finish s r ∧ k<r) :
    s.board (atEven s.pos k)=decide (k≠0) := by
  rcases a with a|⟨h,e⟩
  · exact a.1
  have t := h.forward (show 2*k<2*r by omega)
  dsimp only at t
  rw [g.1,g.2] at t
  cases y : s.board (atEven s.pos k) <;> rw [y] at t <;>
    by_cases u : k=0 <;> simp [u,turn,Direction.left,Direction.right] at t ⊢

theorem to_odd (g : Frame s k) (v : s.board (atEven s.pos k)=decide (k≠0)) :
    OddFrame s k := by
  have l : level (run s (2*k)).pos=level s.pos+((2*k:Nat):Int) := by
    rw [g.1,even_level]
  unfold OddFrame
  rw [run_succ]
  simp only [step]
  rw [fresh l,g.1,g.2,v]
  by_cases u : k=0 <;>
    simp [u,turn,Direction.left,Direction.right,move,atEven,atOdd]

theorem odd_bit (g : OddFrame s k) (a : Clue s k ∨ Finish s r ∧ k<r) :
    s.board (atOdd s.pos k)=false := by
  rcases a with a|⟨h,e⟩
  · exact a.2
  have t := h.forward (show 2*k+1<2*r by omega)
  dsimp only at t
  rw [g.1,g.2] at t
  cases y : s.board (atOdd s.pos k) <;>
    simp [y,turn,Direction.left,Direction.right] at t ⊢

theorem to_even (g : OddFrame s k) (v : s.board (atOdd s.pos k)=false) :
    Frame s (k+1) := by
  have l : level (run s (2*k+1)).pos=level s.pos+((2*k+1:Nat):Int) := by
    rw [g.1,odd_level]
  unfold Frame
  rw [show 2*(k+1)=2*k+1+1 by omega,run_succ]
  simp only [step]
  rw [fresh l,g.1,g.2,v]
  simp [turn,Direction.right,move,atEven,atOdd]
  <;> omega

theorem advance (g : Frame s k) (a : Clue s k ∨ Finish s r ∧ k<r) :
    Clue s k ∧ OddFrame s k ∧ Frame s (k+1) := by
  have u := even_bit g a
  have y := to_odd g u
  have t := odd_bit y a
  exact ⟨⟨u,t⟩,y,to_even y t⟩

#print axioms even_level
#print axioms odd_level
#print axioms even_bit
#print axioms to_odd
#print axioms odd_bit
#print axioms to_even
#print axioms advance
end LangtonsAnt.Foreland.Staircase
