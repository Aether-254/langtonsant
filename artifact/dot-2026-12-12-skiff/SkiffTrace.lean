import SkiffBits
import LumenShape

/-!
# Footprint, speed and timing obligations for the fixed receiver

The latch, prefix, contacts and absence of earlier hits are one
finite predicate. The eventual containment proof is symbolic.
-/
namespace LangtonsAnt.Pigment.Skiff
open Fourteen
set_option maxHeartbeats 780000
variable {s : State} {p : Point} {i n : Nat}

def pair : List Point := [(0,2),(-3,5)]
def old : List Point := [(-1,0),(-2,-1),(-3,0),(-3,1)]
def starter : FiniteState := ⟨pair++old,(0,0),.east⟩

def contacts : List (Point × Nat) :=
  [((-2,0),4),((-3,1),14),((-4,2),52),((-3,0),15),((-2,-1),9),
   ((0,-1),1),((-1,-1),2),((-1,0),3),((-2,1),5),((-3,2),51),((-4,3),53)]
def rear := contacts.map Prod.fst

def Check (i : Nat) (p : Point) :=
  (0≤weight p ∨ p∈rear) ∧ (i<20 → p≠(0,2)) ∧ (i<110 → p≠(-3,5))
instance (i : Nat) (p : Point) : Decidable (Check i p) := by unfold Check;infer_instance

def before : Nat → Bool
  | 0 => true
  | k+1 => before k && decide (Check k (starter.run k).pos)

def touches (u : Point × Nat) := decide (u.2<54 ∧ (starter.run u.2).pos=u.1)

def Probe :=
  before 255=true ∧ Keel.latch (starter.run 255)=true ∧
  (starter.run 255).pos=(5,4) ∧ (starter.run 255).dir=.north ∧
  (starter.run 20).pos=(0,2) ∧ (starter.run 110).pos=(-3,5) ∧
  contacts.all touches=true
instance : Decidable Probe := by unfold Probe;infer_instance

theorem finite (a : before n=true) : ∀ j<n, Check j (run starter.toState j).pos := by
  induction n with
  | zero => intro j b;omega
  | succ n ih =>
    rw [before,Bool.and_eq_true,decide_eq_true_eq] at a
    intro j h
    by_cases e : j=n
    · rw [e,←FiniteState.toState_run];exact a.2
    exact ih a.1 _ (by omega)

theorem protected_tail (q : s.pos=(5,4)) (h : Seal.Track (rotateState .east s)) (k : Nat) :
    6≤weight (run s k).pos := by
  have u := seed_stays h.heading h.matches k
  rw [rotate_run] at u
  have l := u.1
  have c := Keel.ceiling (X:=s.pos.2) (Y:= -s.pos.1) u
  change s.pos.2≤(run s k).pos.2 at l
  change -(run s k).pos.1≤ -s.pos.1+3 at c
  rw [q] at l c
  unfold weight;omega

theorem Probe.safe (a : Probe) (k : Nat) : Check k (run starter.toState k).pos := by
  by_cases h : k<255
  · exact finite a.1 _ h
  obtain ⟨j,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt h)
  have q := (Keel.entered a.2.1).1
  rw [FiniteState.toState_run] at q
  have b := protected_tail (Lumen.placed a.2.2.1) q j
  rw [run_add]
  exact ⟨.inl (by omega),fun h => by omega,fun h => by omega⟩

theorem Probe.sees (a : Probe) (h : p∈rear) : ∃ k<54, (run starter.toState k).pos=p := by
  obtain ⟨⟨q,k⟩,w,rfl⟩ := List.mem_map.mp h
  have l := List.all_eq_true.mp a.2.2.2.2.2.2 _ w
  rw [touches,decide_eq_true_eq] at l
  exact ⟨k,l.1,Lumen.placed l.2⟩

#print axioms finite
#print axioms protected_tail
#print axioms Probe.safe
#print axioms Probe.sees
end LangtonsAnt.Pigment.Skiff
