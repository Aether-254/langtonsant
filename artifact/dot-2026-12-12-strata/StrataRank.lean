import StrataModel

/-!
# Exact Cantor–Bendixson rank

One derivative lowers the budget by one. Rank is zero-based:
a stream whose minimum realizing support is d has rank C−d
in the budget-C space. Hence the whole space disappears after
C+1 derivatives, not C.
-/
namespace LangtonsAnt.Pigment.Strata
open Ledger
set_option maxHeartbeats 0
variable {x y : Stream} {n k C d : Nat}

def Minimal (C : Nat) (x : Stream) := Cap C x ∧ ∀ d<C, ¬Cap d x

theorem increase (l : d≤C) (h : Cap d x) : Cap C x := by
  obtain ⟨f,u,e⟩ := h
  exact ⟨f,Nat.le_trans u l,e⟩

theorem lock_all (h : Local x n C) (p : C≤price x n) (u : Cap C y) (a : Near y x n) :
    y=trace (board x n) := by
  obtain ⟨k,b,v,_⟩ := realize_all (by_prefix.mp u)
  have q := lock (f:=board y k) h ⟨rfl,rfl⟩ (Nat.le_trans v p) (by rwa [b])
  exact b.symm.trans (congrArg readColor q)

theorem isolate (h : Cap C x) (p : C≤price x n) : Isolated (Cap C) x := by
  have g := by_prefix.mp h n
  refine ⟨h,n,?_⟩
  intro y u a
  exact (lock_all g p u a).trans (lock_all g p h (.refl x n)).symm

theorem exposed (h : Minimal C x) : ∃ n, price x n=C := by
  obtain ⟨n,b,u,_⟩ := realize_all (by_prefix.mp h.1)
  exact ⟨n,Nat.le_antisymm u (Nat.le_of_not_lt (fun l => h.2 _ l ⟨_,Nat.le_refl _,b⟩))⟩

theorem accumulate (h : Cap C x) : derive (Cap (C+1)) x := by
  obtain ⟨k,b,u,_⟩ := realize_all (by_prefix.mp h)
  intro n
  obtain ⟨g,_,a,j,l,w,e⟩ := Scribe.alternative (f:=board x k) (distinct _) n
  change g.black.length=price x k+1 at a
  refine ⟨trace g,⟨g,by omega,rfl⟩,?_,?_⟩
  · exact (show Near (trace g) (trace (board x k)) n from shorten w.reads l).trans
      (by rw [b];exact Near.refl _ _)
  intro z
  exact e (congrFun (z.trans b.symm) j)

theorem isolated_minimal : Isolated (Cap C) x ↔ Minimal C x := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro d l p
    apply (isolated_iff.mp h).2
    cases C with
    | zero => omega
    | succ C => exact accumulate (increase (by omega : d≤C) p)
  intro h
  obtain ⟨n,e⟩ := exposed h
  exact isolate h.1 (Nat.le_of_eq e.symm)

theorem derivative (C : Nat) : derive (Cap (C+1))=Cap C := by
  funext x
  apply propext
  refine ⟨?_,accumulate⟩
  intro h
  have z : Cap (C+1) x := by
    have t := adherent h
    rwa [show closure (Cap (C+1))=Cap (C+1) from closed _] at t
  apply Classical.byContradiction
  intro miss
  have p : Minimal (C+1) x := ⟨z,fun d l g => miss (increase (by omega : d≤C) g)⟩
  exact (isolated_iff.mp (isolated_minimal.mpr p)).2 h

theorem exact_derivative (C : Nat) : derive (Exact (C+1))=Cap C := by
  rw [←derive_closure,exact_closure,derivative]

theorem strata (k C : Nat) : peel k (Cap (C+k))=Cap C := by
  induction k generalizing C with
  | zero => rfl
  | succ k ih =>
    rw [peel,show C+(k+1)=C+1+k by omega,ih,derivative]

theorem rank (l : d≤C) (h : Minimal d x) :
    Isolated (peel (C-d) (Cap C)) x := by
  have e : peel (C-d) (Cap C)=Cap d := by
    simpa only [Nat.add_sub_of_le l] using strata (C-d) d
  rw [e,isolated_minimal]
  exact h

theorem singleton : Cap 0 x ↔ x=readColor blank := by
  constructor
  · intro h
    obtain ⟨n,e,u,_⟩ := realize_all (by_prefix.mp h)
    have a : (board x n).black=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero u)
    have b : (board x n).toState=blank := by
      change ({board:=fun p => decide (p∈(board x n).black),pos:=(0,0),dir:=.north}:State)=blank
      simp [a,blank]
    exact e.symm.trans (congrArg readColor b)
  intro h
  exact ⟨⟨[],(0,0),.north⟩,Nat.le_refl 0,by rw [h]; simp [trace,FiniteState.toState,blank]⟩

theorem bottom : Empty (derive (Cap 0)) := by
  intro x h
  have z := adherent h
  rw [show closure (Cap 0)=Cap 0 from closed _] at z
  exact (isolated_iff.mp (isolate (n:=0) z (Nat.zero_le _))).2 h

theorem height (C : Nat) : Height (Cap C) C := by
  have a : peel C (Cap C)=Cap 0 := by simpa only [Nat.zero_add] using strata C 0
  unfold Height; rw [peel,a]
  exact ⟨⟨_,singleton.mpr rfl⟩,bottom⟩

#print axioms isolated_minimal
#print axioms derivative
#print axioms exact_derivative
#print axioms strata
#print axioms rank
#print axioms singleton
#print axioms height
end LangtonsAnt.Pigment.Strata
