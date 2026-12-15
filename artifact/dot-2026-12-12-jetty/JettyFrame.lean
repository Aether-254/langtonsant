import JettyCheck
import DockPhase

/-!
# A half-plane bound with no restriction at all on unqueried ink

Normalize at the launch pose. The charged sites are *initially*
black, on the forward side, and actually queried before the finite
deadline. A visit can be charged at most once. All other ink, including
on an infinite starting board, is unrestricted.
-/
namespace LangtonsAnt.Pigment.Jetty
open Dock
set_option maxHeartbeats 700000
variable {s : State} {n c m : Nat} {ps : List Point}

def Ahead (s : State) (n : Nat) :=
  ∀ k<n, along s.dir s.pos≤along s.dir (run s k).pos

def Covers (s : State) (n : Nat) (ps : List Point) :=
  ∀ k<n, along s.dir s.pos≤along s.dir (run s k).pos →
    s.board (run s k).pos=true → (run s k).pos∈ps

def Crosses (s : State) (n : Nat) :=
  ∃ k≤n, along s.dir (run s k).pos=along s.dir s.pos-1

def place (s : State) (p : Point) :=
  addPoint (negPoint (rotatePoint (eastify s.dir) s.pos)) (rotatePoint (eastify s.dir) p)

theorem placed (s : State) (k : Nat) :
    (run (align s) k).pos=place s (run s k).pos := by
  rw [align,translate_run,rotate_run]
  rfl

theorem initial (s : State) (p : Point) :
    (align s).board (place s p)=s.board p := by
  simp only [align,place,translate,rotateState,subPoint_addPoint,rotatePoint_inverse]

theorem ready (h : Covers s n ps) :
    Indexed (align s) n 0 0 (ps.map (place s)) := by
  intro k l i x q
  rw [←q,placed,initial]
  by_cases b : s.board (run s k).pos=true
  · right
    have t := aligned_x s k
    rw [q,point] at t
    simp only at t
    exact ⟨b,by simp,by simp,List.mem_map.mpr
      ⟨_,h k l (by omega) b,rfl⟩⟩
  left
  simp [b]

theorem crosses (e : check n 141 .east 0 0 c=true)
    (h : Covers s n ps) (l : ps.length≤c) : Crosses s n := by
  have z : (align s).pos=point 141 := (aligned s).1
  have p := sound z (ready h) (c:=c) (by simpa using l) (by rwa [(aligned s).2])
  obtain ⟨k,a,b⟩ := p
  rw [aligned_x] at b
  exact ⟨k,a,by omega⟩

theorem lower (e : check n 141 .east 0 0 c=true)
    (a : Ahead s m) (u : n<m) (h : Covers s n ps) : c<ps.length := by
  by_cases l : c<ps.length
  · exact l
  obtain ⟨k,b,q⟩ := crosses e h (by omega)
  have z := a k (by omega)
  omega

theorem full (f : FiniteState) (n : Nat) : Covers f.toState n f.black :=
  fun _ _ _ b => of_decide_eq_true b

theorem permanent (a : Protected s) (n : Nat) : Ahead s n := fun k _ => a k

#print axioms placed
#print axioms initial
#print axioms ready
#print axioms crosses
#print axioms lower
#print axioms full
end LangtonsAnt.Pigment.Jetty
