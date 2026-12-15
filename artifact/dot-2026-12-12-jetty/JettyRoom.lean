import JettyTrace
import JettyFrame

/-!
# Sharp first-west-crossing time from matching certificates

The finite example attaining the deadline uses exactly the displayed
distinct black sites. The universal direction depends only on a cover
of the active forward ink observed at indices strictly less than n.
-/
namespace LangtonsAnt.Pigment.Jetty
open Dock
set_option maxHeartbeats 650000
variable {n c : Nat} {s : State} {ns : List Nat}

def Sharp (c n : Nat) :=
  (∀ s ps, Covers s n ps → ps.length≤c → Crosses s n) ∧
  (∃ f : FiniteState, f.pos=(0,0) ∧ f.dir=.east ∧ f.black.Nodup ∧
    f.black.length=c ∧ Ahead f.toState n ∧ (run f.toState n).pos.1= -1)

theorem held_iff (ns : List Nat) : Held (sample ns).toState n ↔ Ahead (sample ns).toState n :=
  Iff.rfl

theorem deadline (h : check n 141 .east 0 0 c=true)
    (u : ns.Nodup) (l : ns.length=c) (w : follow n 141 .east (pack ns)=true) :
    Sharp c n := by
  have len : (sample ns).black.length=c := by simp [sample,l]
  have a := witnessed w
  refine ⟨fun _ _ e m => crosses h e m, sample ns,rfl,rfl,?_,len,(held_iff ns).mp a,?_⟩
  · change (ns.map point).Nodup
    apply u.map
    intro i j p b
    exact p (inject b)
  obtain ⟨k,b,y⟩ := crosses h (full (sample ns) n) (Nat.le_of_eq len)
  change (run (sample ns).toState k).pos.1= -1 at y
  by_cases z : k<n
  · have p := a k z;omega
  rw [show n=k by omega]
  exact y

theorem Sharp.criterion (e : Sharp c n) (m : Nat) :
    (∃ f : FiniteState, f.black.length≤c ∧ Ahead f.toState m) ↔ m≤n := by
  constructor
  · rintro ⟨f,l,a⟩
    obtain ⟨j,b,q⟩ := e.1 _ _ (full f n) l
    by_cases t : m≤n
    · exact t
    have v := a j (by omega);omega
  obtain ⟨f,_,_,_,p,a,_⟩ := e.2
  exact fun b => ⟨f,Nat.le_of_eq p,fun i l => a i (by omega)⟩

#print axioms held_iff
#print axioms deadline
#print axioms Sharp.criterion
end LangtonsAnt.Pigment.Jetty
