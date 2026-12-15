import RelayGap
import RelayScore

/-!
# A delayed adversary against putative entrance learners

The learner is only required to stabilize to some 104-clock start
(not necessarily minimal). It can depend on the exact cardinality C
and on the fixed scoring cutoff K. All tests use a single fixed pose.
The adversary concludes with one initially specified finite board.
-/
namespace LangtonsAnt.Pigment.Relay
open Ledger Tiles Guide
set_option maxHeartbeats 0
variable {a : Observer} {C c K n : Nat} {xs : List Bool}

def Input (C : Nat) (f : FiniteState) : Prop :=
  f.black.Nodup ∧ f.black.length=C ∧ f.pos=(0,0) ∧ f.dir=.north ∧ EventuallyStandard f.toState

def Learns (a : Observer) (C : Nat) : Prop :=
  ∀ f : FiniteState, Input C f → ∃ t, Clock t 104 f.toState ∧ Settles (output a f) t

def Score (a : Observer) (f : FiniteState) (K n c : Nat) : Prop :=
  K≤n ∧ changes (output a f) K+c≤changes (output a f) n

theorem witness (h : xs.count true≤C) : Input C (padded xs C) :=
  ⟨unique_pad _ _,mass h,rfl,rfl,padded_standard _ _⟩

theorem raise (w : Learns a C) (l : xs.count true<C)
    (s : Score a (padded xs C) K n c) :
    ∃ k m, Score a (padded (delayAfter xs k) C) K m (c+1) := by
  obtain ⟨t,v,j,old⟩ := w _ (witness (Nat.le_of_lt l))
  let k := n+j+t+104
  let ys := delayAfter xs k
  have q : ys.count true≤C := by unfold ys;rw [cost];omega
  obtain ⟨u,z,i,new⟩ := w _ (witness q)
  have r : t<u := later_padded (by unfold k;omega) v z
  let f := padded xs C
  let g := padded ys C
  have l₀ : n≤k := by unfold k;omega
  have l₁ : K≤k := Nat.le_trans s.1 l₀
  have l₂ : j≤k := by unfold k;omega
  have p : output a g k=t := (common a (quiet xs k C) (Nat.le_refl k)).1.trans (old _ l₂)
  have y : output a g (k+i)=u := new _ (by omega)
  have b := strict (output a g) (Nat.le_add_right k i) (by rw [p,y];omega)
  have l₃ : changes (output a g) K=changes (output a f) K :=
    (common a (quiet xs k C) l₁).2
  have l₄ : changes (output a g) k=changes (output a f) k :=
    (common a (quiet xs k C) (Nat.le_refl _)).2
  have l₅ := monotone (output a f) l₀
  have l₆ : changes (output a f) K+c≤changes (output a f) n := s.2
  refine ⟨k,k+i,by omega,?_⟩
  change changes (output a g) K+(c+1) ≤ changes (output a g) (k+i)
  omega

theorem induce (w : Learns a C) (K : Nat) (u : c≤C) :
    ∃ xs n, xs.count true=c ∧ Score a (padded xs C) K n c := by
  induction c with
  | zero => exact ⟨[],K,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ c ih =>
    obtain ⟨xs,n,b,s⟩ := ih (by omega)
    obtain ⟨k,m,r⟩ := raise w (by omega : xs.count true<C) s
    exact ⟨delayAfter xs k,m,(cost xs k).trans (congrArg Nat.succ b),r⟩

theorem adversary (w : Learns a C) (K : Nat) :
    ∃ f n, Input C f ∧ Score a f K n C ∧ (∀ p∈f.black, Ray p) ∧ Covered f n := by
  obtain ⟨xs,n,b,s⟩ := induce w K (Nat.le_refl C)
  have z := witness (Nat.le_of_eq b)
  rw [full b] at s z
  let m := exposed xs.length (xs.count true)
  refine ⟨initial xs,n+m,z,⟨Nat.le_trans s.1 (Nat.le_add_right _ _),?_⟩,
    fun p h => ray h,covered checked (Nat.le_add_left _ _)⟩
  exact Nat.le_trans s.2 (monotone _ (Nat.le_add_right _ _))

#print axioms raise
#print axioms induce
#print axioms adversary
end LangtonsAnt.Pigment.Relay
