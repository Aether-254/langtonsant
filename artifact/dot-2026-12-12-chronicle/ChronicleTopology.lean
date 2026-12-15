import ChronicleRead

/-!
# A prefix-topological homeomorphism, with exact local moduli

The output contains forced return colors, so the homeomorphism is
not claimed to commute with the shift. The sharp recoverable input
prefix has exactly the length of the list of distinct queries.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger
set_option maxHeartbeats 0
variable {x y z w : Stream} {i k n : Nat}

theorem sync (a : Physical x) (b : Physical y) :
    Near x y n ↔ Near (unpack x) (unpack y) (size x n) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  rw [size_actual]
  exact cylinder_iff (reads s) (reads t)

theorem forward :
    Near (expand z) (expand w) n ↔ Near z w (size (expand z) n) := by
  rw [sync (physical z) (physical w),split,split]

theorem causal (h : Near z w n) : Near (expand z) (expand w) n := by
  have u : size (expand z) n≤n := pace _ _
  exact forward.mpr (h.short u)

def toggle (z : Stream) (i : Nat) : Stream :=
  fun j => if j=i then !(z i) else z j

theorem disagree (z : Stream) (i : Nat) :
    Near z (toggle z i) i ∧ z i≠toggle z i i := by
  constructor
  · intro j l
    simp only [toggle,ite_eq_right (Nat.ne_of_lt l)]
  simp [toggle]

theorem fork (a : Physical x) (n : Nat) :
    ∃ y, Physical y ∧ Near x y n ∧ unpack x (size x n)≠unpack y (size x n) := by
  let i := size x n
  let z := toggle (unpack x) i
  refine ⟨expand z,physical z,?_,?_⟩
  · rw [sync a (physical z),split]
    exact (disagree _ _).1
  rw [split]
  exact (disagree _ _).2

theorem recover_iff (a : Physical x) :
    (∀ y, Physical y → Near x y n → Near (unpack x) (unpack y) k) ↔ k≤size x n := by
  constructor
  · intro h
    obtain ⟨y,b,u,r⟩ := fork a n
    exact Nat.le_of_not_lt (fun l => r (h y b u _ l))
  exact fun l _ b p => ((sync a b).mp p).short l

theorem emit_iff :
    (∀ w, Near z w k → Near (expand z) (expand w) n) ↔ size (expand z) n≤k := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := disagree z k
    exact Nat.le_of_not_lt (fun l => b (forward.mp (h _ a) k l))
  exact fun l _ p => forward.mpr (p.short l)

def ContinuousOn (A : Family) (f : Stream → Stream) :=
  ∀ x, A x → ∀ n, ∃ k, ∀ y, A y → Near x y k → Near (f x) (f y) n

structure Homeomorphism (A : Family) (f g : Stream → Stream) : Prop where
  image : ∀ z, A (f z)
  left : ∀ z, g (f z)=z
  right : ∀ x, A x → f (g x)=x
  direct : ContinuousOn (fun _ => True) f
  inverse : ContinuousOn A g

theorem homeomorphism : Homeomorphism Physical expand unpack := by
  refine ⟨physical,split,fun _ => reassemble,fun _ _ n => ⟨n,fun _ _ => causal⟩,?_⟩
  rintro _ ⟨s,rfl⟩ n
  obtain ⟨k,u⟩ := unbounded s n
  exact ⟨k,(recover_iff ⟨s,rfl⟩).mpr (by rwa [size_actual])⟩

theorem perfect : derive Physical=Physical := by
  funext x
  apply propext
  constructor
  · intro a
    have e := adherent a
    rw [show closure Physical=Physical from closed] at e
    exact e
  intro h n
  obtain ⟨y,b,u,r⟩ := fork h n
  exact ⟨y,b,u.symm,fun e => r (by rw [e])⟩

theorem finite_dense : closure (fun x => ∃ C, Cap C x)=Physical := by
  funext x
  apply propext
  constructor
  · intro h
    apply physical_iff.mpr
    intro n
    obtain ⟨_,⟨_,f,_,rfl⟩,b⟩ := h n
    exact valid_of_near (s:=f.toState) b
  intro h n
  let f := board x n
  exact ⟨trace f,⟨_,f,Nat.le_refl _,rfl⟩,physical_iff.mp h n⟩

#print axioms sync
#print axioms causal
#print axioms fork
#print axioms recover_iff
#print axioms emit_iff
#print axioms homeomorphism
#print axioms perfect
#print axioms finite_dense
end LangtonsAnt.Pigment.Chronicle
