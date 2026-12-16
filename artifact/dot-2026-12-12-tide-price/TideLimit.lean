import TidePrice

/-!
# The limiting completion threshold on finite-price tapes

Boundedness of the prefix thresholds is itself equivalent to
finite-board realizability. For a finite-price tape these thresholds
are eventually constant, without an effective stabilization test.
-/
namespace LangtonsAnt.Pigment.Tide
open Strata Chronicle
set_option maxHeartbeats 840000
variable {x : Stream} {n c d : Nat}

noncomputable def crest (x : Stream) := least (fun c => closure (Good (Cap c)) x)

theorem closure_iff (a : Physical x) :
    closure (Good (Cap c)) x ↔ ∀ n, mu x n≤c :=
  ⟨fun h n => (available a).mp (h n), fun h n => (available a).mpr (h n)⟩

theorem forget (u : closure (Good (Cap c)) x) : Cap c x := by
  rw [←show closure (Cap c)=Cap c from closed _]
  intro n
  obtain ⟨y,h,p⟩ := u n
  exact ⟨y,h.1,p⟩

theorem bounded (a : Physical x) :
    (∃ c, ∀ n, mu x n≤c) ↔ ∃ d, Minimal d x := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨d,_,u⟩ := cheapest (forget ((closure_iff a).mpr h))
    exact ⟨d,u⟩
  rintro ⟨d,h⟩
  exact ⟨d+3,fun n => Nat.le_trans (bounds a n).2
    (Nat.add_le_add_right (by_prefix.mp h.1 n).realize.2.1 3)⟩

theorem divergent (a : Physical x) (b : ¬∃ d, Minimal d x) :
    ∀ c, ∃ n, ∀ m≥n, c<mu x m := by
  intro c
  obtain ⟨n,h⟩ : ∃ n, c<mu x n := by
    apply Classical.byContradiction
    intro e
    exact b ((bounded a).mp ⟨c,fun i => Nat.le_of_not_lt fun l => e ⟨i,l⟩⟩)
  exact ⟨n,fun _ u => Nat.lt_of_lt_of_le h (mono a u)⟩

theorem limit (h : Minimal d x) :
    closure (Good (Cap c)) x ↔ crest x≤c := by
  apply cutoff (P:=fun c => closure (Good (Cap c)) x)
  · obtain ⟨e,a⟩ := (bounded (physical h.1)).mpr ⟨d,h⟩
    exact ⟨e,(closure_iff (physical h.1)).mpr a⟩
  intro _ _ p u n
  obtain ⟨y,v,b⟩ := p n
  exact ⟨y,⟨increase u v.1,v.2⟩,b⟩

theorem supremum (h : Minimal d x) :
    crest x≤c ↔ ∀ n, mu x n≤c :=
  (limit h).symm.trans (closure_iff (physical h.1))

theorem range (h : Minimal d x) :
    d≤crest x ∧ crest x≤d+3 := by
  have c := forget ((limit h).mpr (Nat.le_refl _))
  refine ⟨Nat.le_of_not_lt (fun u => h.2 _ u c),(supremum h).mpr ?_⟩
  intro i
  exact Nat.le_trans (bounds (physical h.1) i).2 (Nat.add_le_add_right
    (by_prefix.mp h.1 i).realize.2.1 3)

theorem peak (h : Minimal d x) : ∃ n, mu x n=crest x := by
  apply Classical.byContradiction
  intro w
  have b := (supremum h).mp (Nat.le_refl _)
  have a (i : Nat) : mu x i<crest x := Nat.lt_of_le_of_ne (b i) (fun e => w ⟨i,e⟩)
  have z := (supremum (c:=crest x-1) h).mpr fun i => by have t := a i;omega
  have r := a 0
  omega

theorem settles (h : Minimal d x) :
    ∃ N, ∀ n≥N, mu x n=crest x ∧ price x n=d := by
  obtain ⟨i,e⟩ := peak h
  obtain ⟨j,g⟩ := exposed h
  refine ⟨i+j,?_⟩
  intro n l
  have b := (supremum h).mp (Nat.le_refl _) n
  have m := mono (physical h.1) (by omega : i≤n)
  obtain ⟨a,u,_⟩ := (by_prefix.mp h.1 n).realize
  have v : Local x j (price x n) :=
    local_cap.mpr ⟨trace (board x n),⟨_,Nat.le_refl _,rfl⟩,a.short (by omega)⟩
  have r := v.realize.2.1
  omega

theorem standard (h : Minimal d x) : crest x=d ↔ Standard x := by
  constructor
  · intro b
    obtain ⟨_,j,l⟩ := isolated_minimal.mpr h
    obtain ⟨z,u,q⟩ := (limit h).mpr (Nat.le_of_eq b) j
    exact l _ u.1 q ▸ u.2
  intro a
  exact Nat.le_antisymm ((limit h).mp (self ⟨h.1,a⟩)) (range h).1

theorem nonstandard (h : Minimal d x) (b : ¬Standard x) :
    d+1≤crest x ∧ crest x≤d+3 := by
  have a := range h
  have p : crest x≠d := fun e => b ((standard h).mp e)
  omega

theorem no_gap :
    HighwayConjecture ↔ ∀ x, Physical x → ∀ n, mu x n=price x n := by
  constructor
  · exact fun h x a n => (free a n).mpr (h _ (board x n).finiteSupport)
  intro a
  apply isolated_reduction.mpr
  intro d x h
  apply (standard h).mp
  obtain ⟨N,u⟩ := settles h
  have t := u N (Nat.le_refl _)
  exact t.1.symm.trans ((a x (physical h.1) N).trans t.2)

#print axioms bounded
#print axioms divergent
#print axioms limit
#print axioms supremum
#print axioms range
#print axioms peak
#print axioms settles
#print axioms standard
#print axioms nonstandard
#print axioms no_gap
end LangtonsAnt.Pigment.Tide
