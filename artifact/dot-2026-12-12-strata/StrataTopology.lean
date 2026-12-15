import Std

/-!
# Limit points in the full binary shift

We use the product topology directly: k-bit prefix cylinders are a
neighborhood basis. The derivative is the ambient set of limit points
and does not silently require membership of a nonclosed set.
-/
namespace LangtonsAnt.Pigment.Strata
set_option maxHeartbeats 0
abbrev Stream := Nat → Bool
abbrev Family := Stream → Prop
variable {x y z : Stream} {n k : Nat} {A B : Family}

def word (x : Stream) (n : Nat) := (List.range n).map x
def Near (x y : Stream) (n : Nat) : Prop := ∀ i<n, x i=y i
def restrict (A : Family) (x : Stream) (n : Nat) : Family := fun y => A y ∧ Near y x n

def closure (A : Family) : Family :=
  fun x => ∀ n, ∃ y, A y ∧ Near y x n
def derive (A : Family) : Family :=
  fun x => ∀ n, ∃ y, A y ∧ Near y x n ∧ y≠x
def peel : Nat → Family → Family
  | 0,A => A
  | k+1,A => derive (peel k A)

def Closed (A : Family) := closure A=A
def Isolated (A : Family) (x : Stream) : Prop :=
  A x ∧ ∃ n, ∀ y, A y → Near y x n → y=x

def DenseIn (B A : Family) := ∀ x, A x → closure B x
def Empty (A : Family) := ∀ x, ¬A x
def Height (A : Family) (k : Nat) := (∃ x, peel k A x) ∧ Empty (peel (k+1) A)

theorem word_eq : word x n=word y n ↔ Near x y n := by
  simp only [word,List.map_inj_left,List.mem_range,Near]

theorem Near.refl (x : Stream) (n : Nat) : Near x x n := fun _ _ => rfl
theorem Near.symm (h : Near x y n) : Near y x n := fun i l => (h i l).symm
theorem Near.trans (h : Near x y n) (g : Near y z n) : Near x z n :=
  fun i l => (h i l).trans (g i l)
theorem Near.short (h : Near x y n) (l : k≤n) : Near x y k :=
  fun i a => h i (Nat.lt_of_lt_of_le a l)

theorem self (h : A x) : closure A x := fun n => ⟨x,h,.refl _ n⟩
theorem adherent (h : derive A x) : closure A x := by
  intro n
  obtain ⟨y,a,u,_⟩ := h n
  exact ⟨y,a,u⟩

theorem isolated_iff : Isolated A x ↔ A x ∧ ¬derive A x := by
  constructor
  · rintro ⟨a,n,p⟩
    refine ⟨a,?_⟩
    intro h
    obtain ⟨y,b,l,d⟩ := h n
    exact d (p y b l)
  rintro ⟨a,w⟩
  refine ⟨a,?_⟩
  apply Classical.byContradiction
  intro h
  apply w
  intro n
  apply Classical.byContradiction
  intro v
  exact h ⟨n,fun y b u => Classical.byContradiction (fun e => v ⟨y,b,u,e⟩)⟩

theorem derive_closure (A : Family) : derive (closure A)=derive A := by
  funext x
  apply propext
  constructor
  · intro h n
    obtain ⟨y,a,t,u⟩ := h n
    have p : ∃ j, y j≠x j := by
      apply Classical.byContradiction
      exact fun e => u (funext (fun i => Classical.byContradiction (fun d => e ⟨i,d⟩)))
    obtain ⟨j,e⟩ := p
    obtain ⟨z,b,m⟩ := a (n+j+1)
    refine ⟨z,b,(m.short (by omega)).trans t,?_⟩
    intro r
    exact e ((m j (by omega)).symm.trans (congrFun r j))
  intro h n
  obtain ⟨y,b,t,u⟩ := h n
  exact ⟨y,self b,t,u⟩

theorem localize (A : Family) (x : Stream) (n : Nat) :
    derive (restrict A x n)=restrict (derive A) x n := by
  funext y
  apply propext
  constructor
  · intro h
    obtain ⟨z,⟨_,b⟩,e,_⟩ := h n
    refine ⟨?_,e.symm.trans b⟩
    intro m
    obtain ⟨w,⟨a,_⟩,u,d⟩ := h m
    exact ⟨w,a,u,d⟩
  rintro ⟨h,b⟩ m
  obtain ⟨z,a,e,d⟩ := h (n+m)
  exact ⟨z,⟨a,(e.short (by omega)).trans b⟩,e.short (by omega),d⟩

theorem restrict_peel (k : Nat) (A : Family) (x : Stream) (n : Nat) :
    peel k (restrict A x n)=restrict (peel k A) x n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [peel,ih,localize,peel]

#print axioms isolated_iff
#print axioms derive_closure
#print axioms restrict_peel
end LangtonsAnt.Pigment.Strata
