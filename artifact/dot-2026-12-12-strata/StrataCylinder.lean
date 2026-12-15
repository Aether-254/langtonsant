import StrataRank

/-!
# Rank within any finite-prefix cylinder

The ambient stream used to name a prefix need not itself be
realizable. After its finite prefix, the remaining zero-based
height is exactly the unused initial-mark budget.
-/
namespace LangtonsAnt.Pigment.Strata
open Ledger
set_option maxHeartbeats 0
variable {x y : Stream} {n k C d : Nat}

theorem local_price (h : Local x n C) : Local x n d ↔ price x n≤d := by
  constructor
  · exact fun u => u.realize.2.1
  intro u
  exact local_cap.mpr ⟨_,⟨_,u,rfl⟩,h.realize.1⟩

theorem budget_survives (h : Local x n C) (l : k≤C) :
    (∃ y, peel k (restrict (Cap C) x n) y) ↔ price x n+k≤C := by
  have q : peel k (Cap C)=Cap (C-k) := by
    simpa only [Nat.sub_add_cancel l] using strata k (C-k)
  rw [restrict_peel,q]
  change (∃ y, Cap (C-k) y ∧ Near y x n) ↔ _
  rw [←local_cap,local_price h]
  omega

theorem cylinder_height (h : Local x n C) :
    Height (restrict (Cap C) x n) (C-price x n) := by
  have u := h.realize.2.1
  refine ⟨(budget_survives h (Nat.sub_le _ _)).mpr (by omega),?_⟩
  by_cases e : price x n=0
  · rw [e,Nat.sub_zero,restrict_peel]
    exact fun y b => (height C).2 y b.1
  intro y b
  have v := (budget_survives h (k:=C-price x n+1) (by omega)).mp ⟨y,b⟩
  omega

theorem min_succ : Minimal (C+1) x ↔ Cap (C+1) x ∧ ¬Cap C x := by
  exact ⟨fun h => ⟨h.1,h.2 _ (Nat.lt_succ_self _)⟩,
    fun h => ⟨h.1,fun d l v => h.2 (increase (by omega) v)⟩⟩

theorem dense (C : Nat) : DenseIn (Minimal C) (Cap C) := by
  induction C with
  | zero =>
    intro x a
    exact self ⟨a,fun d l => (Nat.not_lt_zero d l).elim⟩
  | succ C ih =>
    intro x h n
    by_cases t : Cap C x
    · obtain ⟨y,a,u⟩ := ih _ t n
      obtain ⟨_,k,e⟩ := isolated_minimal.mpr a
      obtain ⟨z,b,r,w⟩ := accumulate a.1 (n+k)
      have miss : ¬Cap C z := fun j => w (e z j (r.short (by omega)))
      exact ⟨z,min_succ.mpr ⟨b,miss⟩,(r.short (by omega)).trans u⟩
    exact ⟨x,min_succ.mpr ⟨h,t⟩,Near.refl _ _⟩

theorem neighboring (h : Local x n C) :
    ∃ y, Minimal C y ∧ Near y x n := by
  obtain ⟨z,u,e⟩ := local_cap.mp h
  obtain ⟨y,v,t⟩ := dense C z u n
  exact ⟨y,v,t.trans e⟩

theorem min_present (h : Minimal C x) :
    ∃ f, frame f ∧ f.black.Nodup ∧ f.black.length=C ∧ trace f=x ∧ ∃ n, Covered f n := by
  obtain ⟨n,q,u,v⟩ := realize_all (by_prefix.mp h.1)
  have a : C≤price x n :=
    Nat.le_of_not_lt (fun l => h.2 _ l ⟨_,Nat.le_refl _,q⟩)
  exact ⟨board x n,⟨rfl,rfl⟩,distinct _,Nat.le_antisymm u a,q,n,v⟩

theorem visible_min {f : FiniteState} (a : frame f) (u : f.black.Nodup)
    (p : Covered f n) : Minimal f.black.length (trace f) := by
  have b : f.black ⊆ (board (trace f) n).black := fun x h =>
    (on_frame a n x).mpr ⟨p x h,h⟩
  exact isolated_minimal.mp (isolate (n:=n) ⟨f,Nat.le_refl _,rfl⟩ (u.length_le_of_subset b))

#print axioms budget_survives
#print axioms cylinder_height
#print axioms dense
#print axioms neighboring
#print axioms min_present
#print axioms visible_min
end LangtonsAnt.Pigment.Strata
