import SignTraceLocal
import ActiveCompact
import ChronicleModel

/-!
# Moving read limits and finite returns

A state z is a read limit along S if each finite initial read word of z
appears at arbitrarily late offsets of s selected by S. No control of the
unqueried colors, or of the absolute poses at these offsets, is required.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

def Along (s : State) (S : Nat → Prop) (z : State) :=
  ∀ N B, ∃ t, B≤t ∧ S t ∧ ∀ i, i<N → readColor s (t+i)=readColor z i

def Cluster (s z : State) := Along s (fun _ => True) z

theorem Along.cluster (h : Along s S z) : Cluster s z := by
  intro N B
  obtain ⟨t,ht,_,hh⟩ := h N B
  exact ⟨t,ht,trivial,hh⟩

theorem Along.shift (h : Along s S z) (a : Nat) : Cluster s (run z a) := by
  intro N B
  obtain ⟨t,ht,_,hh⟩ := h (a+N) B
  refine ⟨t+a,by omega,trivial,?_⟩
  intro i hi
  rw [Nat.add_assoc,hh _ (by omega),readColor,readColor,run_add]

theorem normalized (s : State) (t a d : Nat) :
    Hit s (t+a) d ↔ Hit (snap s t) a d := by
  rw [Hit,Hit,Delta.Same,Delta.Same,Nat.add_assoc,run_add,run_add s t a,
    at_step (run s t) (a+d),at_step (run s t) a]
  exact ⟨(world_iso (run s t).dir (run s t).pos).injects,congrArg (absolute (run s t))⟩

theorem observe (h : ∀ i, i<N → readColor s (t+i)=readColor z i)
    (hn : a+d≤N) : Hit s (t+a) d ↔ Hit z a d := by
  have hu (i : Nat) (hi : i<N) : readColor (snap s t) i=readColor (snap z 0) i := by
    rw [snap_read,snap_read,Nat.zero_add]
    exact h i hi
  have hx (i : Nat) (hi : i≤N) : (run (snap s t) i).pos=(run (snap z 0) i).pos :=
    (prefix_pose ((north_zero _).1.trans (north_zero _).1.symm)
      ((north_zero _).2.trans (north_zero _).2.symm) hu i hi).1
  rw [normalized,show Hit z a d=Hit z (0+a) d by rw [Nat.zero_add],
    normalized z,Hit,Hit,Delta.Same,Delta.Same,hx _ hn,hx a (by omega)]

end LangtonsAnt.SignTrace.Grid.Local.Limit
