import EchoPose

/-!
# Both sides of an ambiguity can witness the exact cap

Positive examples can be padded behind the translating tail.
Negative examples can be enlarged one site at a time using the
delayed insertion lemma. Both alternatives can use the given pose.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {C n : Nat} {f : FiniteState} {Q : State → Prop}

def At (Q : State → Prop) (f : FiniteState) (C n : Nat) : Prop :=
  ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=C ∧ Match f g n ∧ Q g.toState

def Clash (Q : State → Prop) (f : FiniteState) (C n : Nat) : Prop :=
  At Q f C n ∧ At (fun s => ¬Q s) f C n

theorem add_until (pin : Pinned Q) (d : f.black.Nodup)
    (u : f.black.length≤C) (neg : ¬Q f.toState) (n : Nat) :
    At (fun s => ¬Q s) f C n := by
  obtain ⟨k,rfl⟩ := Nat.le.dest u
  clear u
  induction k with
  | zero => exact ⟨f,d,rfl,⟨rfl,rfl,fun _ _ => rfl⟩,neg⟩
  | succ k ih =>
    obtain ⟨a,e,b,w,_⟩ := ih
    obtain ⟨_,_,g,l,h,z,_,q⟩ := Ledger.insert pin e n
    exact ⟨g,h,by rw [l,List.length_cons];omega,w.trans z,q⟩

theorem negative_iff (pin : Pinned Q) (inv : Invariant Q) :
    ¬Safe Q f C n ↔ At (fun s => ¬Q s) f C n := by
  constructor
  · intro h
    obtain ⟨g,d,l,w,y⟩ : ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤C ∧
        Same g.toState f.toState n ∧ ¬Q g.toState := by
      apply Classical.byContradiction
      intro e
      exact h (fun g a b t => Classical.byContradiction (fun s => e ⟨g,a,b,t,s⟩))
    obtain ⟨z,c,r,x,a,j⟩ := reset g f d
    have m : Match f z n := ⟨x,a,fun k i => (j k).trans (w k i)⟩
    obtain ⟨b,k,u,e,q⟩ := add_until pin c (show z.black.length≤C by omega)
      (fun p => y (inv j p)) n
    exact ⟨b,k,u,m.trans e,q⟩
  rintro ⟨g,d,l,w,y⟩ h
  exact y (h g d (Nat.le_of_eq l) w.reads)

theorem clash_iff (pin : Pinned Q) (inv : Invariant Q) (event : Event Q) :
    Clash Q f C n ↔ Possible Q C (tape f.toState n) ∧ ¬Safe Q f C n :=
  and_congr (precise inv event).symm (negative_iff pin inv).symm

#print axioms add_until
#print axioms negative_iff
#print axioms clash_iff
end LangtonsAnt.Pigment.Echo
