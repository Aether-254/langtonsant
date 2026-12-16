import BuoyRank

/-!
# Exact-count, minimum-price and ambient forms of the rank theorem

Exact-count and minimum-price differ before taking closure. The
positive-order derivatives of all three standard families coincide
as *ambient sets*, even without filtering the limit points. Their
possible nonstandard members are not identified here.
-/
namespace LangtonsAnt.Pigment.Buoy
open Strata
set_option maxHeartbeats 760000
variable {x : Stream} {A B : Family} {d C k : Nat}

theorem present (h : Minimal C x) : Exact C x := by
  obtain ⟨f,b,u,a,e,_⟩ := min_present h
  exact ⟨f,b,u,a,e⟩

theorem at_most (h : Exact C x) : Cap C x := by
  obtain ⟨f,_,_,a,e⟩ := h
  exact ⟨f,Nat.le_of_eq a,e⟩

theorem close_equal (lo : ∀ y, Minimal C y → A y) (hi : ∀ y, A y → Cap C y) :
    closure (Good A)=closure (Good (Cap C)) := by
  funext y
  apply propext
  constructor
  · intro a i
    obtain ⟨z,h,e⟩ := a i
    exact ⟨z,⟨hi z h.1,h.2⟩,e⟩
  intro a i
  obtain ⟨z,h,e⟩ := a i
  obtain ⟨w,u,v⟩ := dense C z h i
  exact ⟨w,⟨lo w u.1,u.2⟩,v.trans e⟩

theorem closures (C : Nat) :
    closure (Good (Minimal C))=closure (Good (Cap C)) ∧
    closure (Good (Exact C))=closure (Good (Cap C)) :=
  ⟨close_equal (fun _ h => h) (fun _ h => h.1),
   close_equal (fun _ h => present h) (fun _ h => at_most h)⟩

theorem advance (k : Nat) (A : Family) : peel (k+1) A=peel k (derive A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [peel,ih,peel]

theorem peeled (e : closure A=closure B) (k : Nat) : peel (k+1) A=peel (k+1) B := by
  rw [advance,advance,←derive_closure A,e,derive_closure]

theorem equal_after (C k : Nat) :
    peel (k+1) (Good (Minimal C))=peel (k+1) (Good (Cap C)) ∧
    peel (k+1) (Good (Exact C))=peel (k+1) (Good (Cap C)) :=
  ⟨peeled (closures C).1 k,peeled (closures C).2 k⟩

theorem vanishes (h : Empty A) (k : Nat) : Empty (peel k A) := by
  induction k with
  | zero => exact h
  | succ i ih =>
    intro y b
    obtain ⟨z,m,_⟩ := b 0
    exact ih z m

theorem upper (h : Minimal d x) (u : peel k (Cap C) x) : d+k≤C := by
  induction k generalizing C with
  | zero => exact Nat.le_of_not_lt (fun b => h.2 _ b u)
  | succ i ih =>
    rw [advance] at u
    cases C with
    | zero => exact (vanishes Strata.bottom i x u).elim
    | succ j =>
      rw [derivative] at u
      have a := ih u
      omega

theorem relative_iff (h : Good (Minimal d) x) : layer k (Cap C) x ↔ d+k≤C := by
  constructor
  · intro u
    exact upper h.1 (mono_peel (A:=Good (Cap C)) (B:=Cap C) (fun _ a => a.1)
      k x (retained k _ x u).1)
  intro b
  rw [show C=C-k+k by omega,layers]
  exact ⟨increase (by omega) h.1.1,h.2⟩

theorem ambient_iff (h : Good (Minimal d) x) :
    peel k (Good (Cap C)) x ↔ d+k≤C := by
  constructor
  · exact fun u => upper h.1
      (mono_peel (A:=Good (Cap C)) (B:=Cap C) (fun _ a => a.1) k x u)
  exact fun b => (retained k _ x ((relative_iff h).mpr b)).1

theorem ambient_rank (b : d≤C) (h : Good (Minimal d) x) :
    Isolated (peel (C-d) (Good (Cap C))) x := by
  rw [isolated_iff,←peel,ambient_iff h,ambient_iff h]
  omega

#print axioms closures
#print axioms equal_after
#print axioms upper
#print axioms relative_iff
#print axioms ambient_iff
#print axioms ambient_rank
end LangtonsAnt.Pigment.Buoy
