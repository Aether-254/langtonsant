import BuoyPrice

/-!
# Cantor–Bendixson layers inside standard tapes

The relative derivative retains only standard limits on each step.
Among standard tapes it agrees here with taking ambient derivatives
first and filtering at the end. No closure of the standard class in
the ambient binary shift is assumed.
-/
namespace LangtonsAnt.Pigment.Buoy
open Strata
set_option maxHeartbeats 790000
variable {A B : Family} {x : Stream} {n k C d : Nat}

def layer : Nat → Family → Family
  | 0,A => Good A
  | i+1,A => Good (derive (layer i A))

theorem mono_derive (p : ∀ x, A x → B x) :
    ∀ x, derive A x → derive B x := by
  intro x h n
  obtain ⟨y,a,e,b⟩ := h n
  exact ⟨y,p _ a,e,b⟩

theorem mono_peel (p : ∀ x, A x → B x) (k : Nat) :
    ∀ x, peel k A x → peel k B x := by
  induction k with
  | zero => exact p
  | succ _ ih => exact mono_derive ih

theorem step_cap (C : Nat) :
    Good (derive (Good (Cap (C+1))))=Good (Cap C) := by
  funext x
  apply propext
  constructor
  · intro h
    have a := mono_derive (A:=Good (Cap (C+1))) (B:=Cap (C+1)) (fun _ u => u.1) _ h.1
    rw [derivative] at a
    exact ⟨a,h.2⟩
  intro h
  exact ⟨mono_derive (A:=Good (Minimal (C+1))) (B:=Good (Cap (C+1)))
    (fun _ u => ⟨u.1.1,u.2⟩) _ (higher h (Nat.lt_succ_self _)),h.2⟩

theorem step_min (C : Nat) :
    Good (derive (Good (Minimal (C+1))))=Good (Cap C) := by
  funext x
  apply propext
  constructor
  · intro h
    rw [←step_cap]
    exact ⟨mono_derive (A:=Good (Minimal (C+1))) (B:=Good (Cap (C+1)))
      (fun _ u => ⟨u.1.1,u.2⟩) _ h.1,h.2⟩
  exact fun h => ⟨higher h (Nat.lt_succ_self _),h.2⟩

theorem layers (k C : Nat) : layer k (Cap (C+k))=Good (Cap C) := by
  induction k generalizing C with
  | zero => rfl
  | succ i ih =>
    rw [layer,show C+(i+1)=C+1+i by omega,ih,step_cap]

theorem retained (k : Nat) (A : Family) :
    ∀ x, layer k A x → Good (peel k (Good A)) x := by
  induction k with
  | zero => exact fun _ h => ⟨h,h.2⟩
  | succ i ih =>
    intro x h
    exact ⟨mono_derive (A:=layer i A) (B:=peel i (Good A))
      (fun y z => (ih y z).1) _ h.1,h.2⟩

theorem ambient (k C : Nat) : Good (peel k (Good (Cap (C+k))))=Good (Cap C) := by
  funext x
  apply propext
  constructor
  · intro h
    have a := mono_peel (A:=Good (Cap (C+k))) (B:=Cap (C+k)) (fun _ t => t.1) k _ h.1
    rw [strata] at a
    exact ⟨a,h.2⟩
  rw [←layers k C]
  exact retained k _ x

theorem locked (h : Good (Minimal d) x) :
    ∃ n, Strata.price x n=d ∧ ∀ y, Cap d y → Near y x n → y=x := by
  obtain ⟨n,e⟩ := exposed h.1
  have l := by_prefix.mp h.1.1 n
  exact ⟨n,e,fun _ u p => (lock_all l (Nat.le_of_eq e.symm) u p).trans
    (lock_all l (Nat.le_of_eq e.symm) h.1.1 (.refl x n)).symm⟩

theorem isolated : Isolated (Good (Cap C)) x ↔ Good (Minimal C) x := by
  constructor
  · intro h
    refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
    intro d l p
    obtain ⟨n,u⟩ := h.2
    obtain ⟨y,a,b,z⟩ := higher (C:=d) (D:=C) ⟨p,h.1.2⟩ l n
    exact z (u _ ⟨a.1.1,a.2⟩ b)
  intro h
  obtain ⟨n,_,e⟩ := locked h
  exact ⟨⟨h.1.1,h.2⟩,n,fun y u => e y u.1⟩

theorem rank (b : d≤C) (h : Good (Minimal d) x) :
    Isolated (layer (C-d) (Cap C)) x ∧ ¬layer (C-d+1) (Cap C) x := by
  have e : layer (C-d) (Cap C)=Good (Cap d) := by
    simpa only [Nat.add_sub_of_le b] using layers (C-d) d
  rw [layer,e]
  have t := isolated.mpr h
  exact ⟨t,fun u => (isolated_iff.mp t).2 u.1⟩

theorem bottom : Good (Cap 0) (readColor blank) :=
  ⟨singleton.mpr rfl,12080,blank_standard.2⟩

theorem height (C : Nat) : Height (Good (Cap C)) C := by
  have top : Good (peel C (Good (Cap C)))=Good (Cap 0) := by
    simpa only [Nat.zero_add] using ambient C 0
  refine ⟨⟨_,(show Good (peel C (Good (Cap C))) (readColor blank) by
    rw [top];exact bottom).1⟩,?_⟩
  exact fun x h => (Strata.height C).2 x
    (mono_peel (A:=Good (Cap C)) (B:=Cap C) (fun _ a => a.1) _ _ h)

#print axioms step_cap
#print axioms step_min
#print axioms layers
#print axioms ambient
#print axioms locked
#print axioms isolated
#print axioms rank
#print axioms height
end LangtonsAnt.Pigment.Buoy
