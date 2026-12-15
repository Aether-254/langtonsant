import DockLower
import Fuse104

/-!
# Immediate protected lag-104 launches have sharp cost thirteen

The forward half-plane must be protected from the beginning: no
earlier transient is admitted here. Only the initial black sites in
that half-plane require a finite cover. In particular they may be a
small part of an arbitrarily large (or even infinite) full board.
-/
namespace LangtonsAnt.Pigment.Dock
open Fuse
set_option maxHeartbeats 700000
variable {f : FiniteState} {s : State} {ps : List Point} {v : Point} {C : Nat}

theorem immediate_reads (a : Protected s) (u : Covers s ps)
    (h : Periodic s) :
    13≤ps.length ∧ (ps.length≤13 → Signal s 78) := by
  obtain ⟨g,_,_,_,e⟩ := trim a u
  have p : Periodic g.toState :=
    fun k => (e (k+104)).trans ((h k).trans (e k).symm)
  obtain ⟨i,m⟩ := (periodic_iff g.finiteSupport).mp p
  have z : Signal s i := fun k => (e k).symm.trans (m k)
  have c := half_price a u z
  refine ⟨c.1,?_⟩
  intro l
  have b := c.2 l
  subst i
  exact z

theorem immediate (a : Protected s) (u : Covers s ps)
    (h : HighwayFrom s 0 104 v) :
    13≤ps.length ∧ (ps.length≤13 → Signal s 78) :=
  immediate_reads a u (fun _ => h.reads_periodic (Nat.zero_le _))

theorem own (f : FiniteState) : Covers f.toState f.black :=
  fun _ _ x => of_decide_eq_true x

theorem equality (a : Protected f.toState) (h : HighwayFrom f.toState 0 104 v)
    (l : f.black.length≤13) :
    ∃ r w, translate w (rotateState r f.toState)=(bare 78).toState :=
  forced a ((immediate a (own f) h).2 l) l

def Feasible (C : Nat) :=
  ∃ g : FiniteState, Protected g.toState ∧ g.black.length≤C ∧
    ∃ w, HighwayFrom g.toState 0 104 w

theorem sharp : Feasible C ↔ 13≤C := by
  constructor
  · rintro ⟨g,a,l,w,h⟩
    exact Nat.le_trans (immediate a (own g) h).1 l
  intro l
  obtain ⟨w,_,h,_⟩ := launch_clock pilot frequency
  exact ⟨pilot,(signal frequency).mpr (finite.mpr candidate.1),
    Nat.le_trans (Nat.le_of_eq cost) l,w,h⟩

#print axioms immediate_reads
#print axioms immediate
#print axioms equality
#print axioms sharp
end LangtonsAnt.Pigment.Dock
