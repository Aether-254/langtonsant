import PlaneTrace
import JettyFrame

/-!
# Transfer the bounded checks to an arbitrary starting pose

Only initially black cells actually encountered at indices < n
need to be covered. The goal event at index n precedes any read
there. All other cells may be chosen arbitrarily.
-/
namespace LangtonsAnt.Pigment.Plane
open Dock
set_option maxHeartbeats 850000
variable {s : State} {n c : Nat} {goal : Point → Bool} {ps : List Point}

def Covers (s : State) (n : Nat) (ps : List Point) :=
  ∀ k<n, s.board (run s k).pos=true → (run s k).pos∈ps

def displacement (s : State) (k : Nat) : Point := subPoint (run s k).pos s.pos
def v (s : State) (k : Nat) := rotatePoint (eastify s.dir) (displacement s k)
def chart (s : State) := translate (10,10) (align s)
def place (s : State) (p : Point) := addPoint (10,10) (Jetty.place s p)

theorem placed (s : State) (k : Nat) :
    (run (chart s) k).pos=place s (run s k).pos := by
  rw [chart,translate_run]
  simp only [translate,Jetty.placed,place]

theorem shifted (s : State) (k : Nat) : off (run (chart s) k).pos=v s k := by
  rw [placed]
  unfold v displacement place Jetty.place
  cases e : eastify s.dir <;> apply Prod.ext <;>
    simp only [off,subPoint,rotatePoint,negPoint,addPoint] <;> omega

theorem initial (s : State) (p : Point) :
    (chart s).board (place s p)=s.board p := by
  simp only [chart,place,translate,subPoint_addPoint,Jetty.initial]

theorem ready (h : Covers s n ps) : Jetty.Indexed (chart s) n 0 0 (ps.map (place s)) := by
  intro k l i _ q
  rw [←q,placed,initial]
  by_cases b : s.board (run s k).pos=true
  · exact .inr ⟨b,by simp,by simp,List.mem_map.mpr ⟨_,h k l b,rfl⟩⟩
  left
  simp [b]

theorem crosses (g : go goal n 351 .east 0 0 c=true) (h : Covers s n ps)
    (l : ps.length≤c) : ∃ j≤n, goal (v s j)=true := by
  have z : (chart s).pos=Jetty.point 351 := by
    simp only [chart,translate,(aligned s).1]
    rfl
  have d : (chart s).dir=.east := (aligned s).2
  obtain ⟨j,u,q⟩ := sound z (ready h) (c:=c) (goal:=goal)
    (by simpa using l) (by rwa [d])
  exact ⟨j,u,by rwa [shifted] at q⟩

theorem full (f : FiniteState) (n : Nat) : Covers f.toState n f.black :=
  fun _ _ b => of_decide_eq_true b

theorem sample_v (ns : List Nat) (k : Nat) :
    v (sample ns).toState k=off (run (sample ns).toState k).pos := rfl

theorem realized {ns : List Nat} (h : path goal n 351 .east (Jetty.pack ns)=true) :
    ∀ j<n, goal (v (sample ns).toState j)=false := by
  intro j l
  rw [sample_v]
  exact witness h _ l

#print axioms shifted
#print axioms ready
#print axioms crosses
#print axioms full
#print axioms realized
end LangtonsAnt.Pigment.Plane
