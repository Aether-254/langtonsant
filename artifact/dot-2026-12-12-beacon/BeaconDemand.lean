import BeaconLine
import RelayScore

/-!
# Delayed changes of an arbitrary phase observable

A scripted input with c active markers has phase (16+28c) mod 104.
Any statistic separating successive values in this cycle forces
one late revision per new marker, with exact total C known.
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {α : Type} {C c K n : Nat} {xs : List Bool}
  {a : List Bool → α} {g : Nat → α}

def slot (c : Nat) := (16+28*c)%104
def Separating (g : Nat → α) := ∀ c, g (slot c)≠g (slot (c+1))
def reports (a : List Bool → α) (f : FiniteState) (n : Nat) := a (tape f.toState n)

def Learns (g : Nat → α) (a : List Bool → α) (C : Nat) :=
  ∀ f, Input C f → ∃ i, Phase f.toState i ∧ Settles (reports a f) (g i)

theorem sample_phase (xs : List Bool) (C : Nat) :
    Phase (sample xs C).toState (slot (xs.count true)) := by
  refine ⟨Relay.time xs,⟨_,stationary xs C⟩,?_⟩
  unfold Relay.time Tiles.latency slot
  omega

theorem required (h : Learns g a C) (l : xs.count true≤C) :
    Settles (reports a (sample xs C)) (g (slot (xs.count true))) := by
  obtain ⟨i,p,w⟩ := h _ (input l)
  rwa [unique p (sample_phase _ _)] at w

variable [DecidableEq α]

def Budget (a : List Bool → α) (C K B : Nat) :=
  ∀ f, Input C f → ∀ n≥K, changes (reports a f) n≤changes (reports a f) K+B

def score (a : List Bool → α) (f : FiniteState) (K n c : Nat) :=
  K≤n ∧ changes (reports a f) K+c ≤ changes (reports a f) n

theorem raise (h : Learns g a C) (d : Separating g) (l : xs.count true<C)
    (s : score a (sample xs C) K n c) :
    ∃ k m, score a (sample (Relay.delayAfter xs k) C) K m (c+1) := by
  obtain ⟨j,old⟩ := required h (Nat.le_of_lt l)
  let k := n+j
  let ys := Relay.delayAfter xs k
  have q : ys.count true≤C := by unfold ys;rw [Relay.cost];omega
  obtain ⟨i,new⟩ := required h q
  let f := sample xs C
  let z := sample ys C
  have l₀ : n≤k := Nat.le_add_right _ _
  have l₁ : K≤k := Nat.le_trans s.1 l₀
  have e (u : Nat) (b : u≤k) : reports a z u=reports a f u :=
    congrArg a (tape_eq.mpr (shorten (quiet xs k C) b))
  have v : reports a z k≠reports a z (k+i) := by
    rw [e k (Nat.le_refl _),old _ (Nat.le_add_left _ _),new (k+i) (by omega)]
    unfold ys;rw [Relay.cost]
    exact d _
  have b := Relay.strict (reports a z) (Nat.le_add_right k i) v
  have x : changes (reports a z) K=changes (reports a f) K :=
    Relay.overlap (fun i u => e i (Nat.le_trans u l₁))
  have y := Relay.overlap e
  have p := Relay.monotone (reports a f) l₀
  have r : changes (reports a f) K+c≤changes (reports a f) n := s.2
  refine ⟨k,k+i,by omega,?_⟩
  change changes (reports a z) K+(c+1)≤changes (reports a z) (k+i)
  omega

theorem builds (h : Learns g a C) (d : Separating g) (K : Nat) (u : c≤C) :
    ∃ xs n, xs.count true=c ∧ score a (sample xs C) K n c := by
  induction c with
  | zero => exact ⟨[],K,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ c ih =>
    obtain ⟨xs,n,b,s⟩ := ih (by omega)
    obtain ⟨k,m,r⟩ := raise h d (by omega : xs.count true<C) s
    exact ⟨Relay.delayAfter xs k,m,(Relay.cost xs k).trans (congrArg Nat.succ b),r⟩

theorem adversary (h : Learns g a C) (d : Separating g) (K : Nat) :
    ∃ f n, Input C f ∧ score a f K n C ∧ (∀ p∈f.black, Tiles.Ray p) ∧ Covered f n := by
  obtain ⟨xs,n,b,s⟩ := builds h d K (Nat.le_refl C)
  have z := input (Nat.le_of_eq b)
  have full : sample xs C=Tiles.initial xs := by simp [sample,b]
  rw [full] at s z
  let m := Tiles.exposed xs.length (xs.count true)
  refine ⟨Tiles.initial xs,n+m,z,⟨Nat.le_trans s.1 (Nat.le_add_right _ _),?_⟩,
    fun p t => Tiles.ray t,Tiles.covered Tiles.checked (Nat.le_add_left _ _)⟩
  exact Nat.le_trans s.2 (Relay.monotone _ (Nat.le_add_right _ _))

#print axioms sample_phase
#print axioms required
#print axioms raise
#print axioms adversary
end LangtonsAnt.Pigment.Beacon
