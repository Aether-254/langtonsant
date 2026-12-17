import DrawlineLast

/-!
# Charge the final jump to a single cone

A gap of at least C between the witness index j and the last
landmark a pays the whole fresh charge on its own. Otherwise
use a itself and the elementary alternating-axis speed.
-/
namespace LangtonsAnt.Foreland.Drawline
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def Timed (s : State) (i N C : Nat) : Prop :=
  ∃ k, Source s i N k ∧
    42*box (run s k).pos (run s N).pos≤N-max i k+22*C

theorem near (b : i≤a) (z : Source s i N a) (l : j≤a)
    (h : 42*box (run s j).pos (run s N).pos≤N-a+C) (e : a<j+C) :
    Timed s i N C := by
  have w := reach (run s j) (a-j)
  rw [←run_add,show j+(a-j)=a by omega] at w
  have t := triangle (run s a).pos (run s j).pos (run s N).pos
  exact ⟨a,z,by omega⟩

theorem far (b : i≤j) (l : a≤N)
    (h : 42*box (run s j).pos (run s N).pos≤N-a+C) (e : j+C≤a)
    (g : Timed s i j C) : Timed s i N C := by
  obtain ⟨k,w,v⟩ := g
  have y := triangle (run s k).pos (run s j).pos (run s N).pos
  have t := w.within b
  refine ⟨k,?_,by omega⟩
  rcases w with d|⟨x,u,z⟩
  · exact .inl d
  exact .inr ⟨x,by omega,z⟩

theorem raw (u : EastClock) (s : State) (l : i≤N) : Timed s i N (cost 42) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    obtain ⟨a,b,z,j,m,w⟩ := before u s l
    by_cases e : j≤i
    · exact ⟨j,.inl e,by omega⟩
    by_cases v : a<j+cost 42
    · exact near b z m w v
    have g : j<N := by
      rcases z with d|⟨_,d,_⟩ <;> omega
    exact far (by omega) (z.within l) w (by omega) (ih j g (by omega))

#print axioms near
#print axioms far
#print axioms raw
end LangtonsAnt.Foreland.Drawline
