import StrataCylinder
import EntranceChecker

/-!
# Capwise density is equivalent to the full conjecture

Density must be tested separately in every fixed cap. Isolated
streams in a given cap cannot be missed by a dense subclass of
that cap. Every finite-board stream belongs to one such stratum.
This is a reduction; density is not assumed to have been proved.
-/
namespace LangtonsAnt.Pigment.Strata
open Ledger
set_option maxHeartbeats 0
variable {x : Stream} {C : Nat} {s : State}

def Standard (x : Stream) := ∃ t, ∀ j, x (t+j)=standardColor j
def Good (A : Family) : Family := fun x => A x ∧ Standard x

theorem standard_trace : Standard (readColor s) ↔ EventuallyStandard s := by
  constructor
  · rintro ⟨t,w⟩
    exact ⟨t,_,diagonal_rotated_southwest _,standard_of_trace w⟩
  rintro ⟨t,_,_,a⟩
  exact ⟨t,a.2⟩

theorem cheapest (h : Cap C x) : ∃ d≤C, Minimal d x := by
  obtain ⟨d,u,p⟩ := exists_first_nat (fun c => Cap c x) ⟨C,h⟩
  exact ⟨d,Nat.le_of_not_lt (fun l => p C l h),u,p⟩

theorem mandatory (h : DenseIn (Good (Cap C)) (Cap C)) (u : Minimal C x) :
    Standard x := by
  obtain ⟨_,n,b⟩ := isolated_minimal.mpr u
  obtain ⟨y,⟨a,z⟩,e⟩ := h x u.1 n
  rwa [b y a e] at z

theorem direct (h : HighwayConjecture) (a : Cap C x) : Standard x := by
  obtain ⟨f,_,rfl⟩ := a
  exact standard_trace.mpr (h _ f.finiteSupport)

theorem isolated_reduction :
    HighwayConjecture ↔ ∀ C x, Minimal C x → Standard x := by
  constructor
  · exact fun h _ _ m => direct h m.1
  intro q s fs
  obtain ⟨f,rfl⟩ := finiteSupport_representable s fs
  obtain ⟨d,_,u⟩ := cheapest (C:=f.black.length) (x:=trace f) ⟨f,Nat.le_refl _,rfl⟩
  exact standard_trace.mp (q d _ u)

theorem density_iff :
    HighwayConjecture ↔ ∀ C, DenseIn (Good (Cap C)) (Cap C) := by
  constructor
  · exact fun h _ _ a => self ⟨a,direct h a⟩
  intro h
  exact isolated_reduction.mpr (fun C _ u => mandatory (h C) u)

theorem minimal_density_iff :
    HighwayConjecture ↔ ∀ C, DenseIn (Good (Minimal C)) (Cap C) := by
  constructor
  · intro h C x a n
    obtain ⟨y,b,z⟩ := dense C x a n
    exact ⟨y,⟨b,direct h b.1⟩,z⟩
  intro h
  apply density_iff.mpr
  intro C x a n
  obtain ⟨y,⟨b,z⟩,e⟩ := h C x a n
  exact ⟨y,⟨b.1,z⟩,e⟩

theorem exact_density_iff :
    HighwayConjecture ↔ ∀ C, DenseIn (Good (Exact C)) (Cap C) := by
  have inside : ∀ C x, Exact C x → Cap C x := by
    rintro C x ⟨f,_,_,u,e⟩
    exact ⟨f,Nat.le_of_eq u,e⟩
  constructor
  · intro h C x a n
    obtain ⟨y,b,z⟩ := local_exact.mp (by_prefix.mp a n)
    exact ⟨y,⟨b,direct h (inside _ _ b)⟩,z⟩
  intro h
  apply density_iff.mpr
  intro C x a n
  obtain ⟨y,⟨b,z⟩,e⟩ := h C x a n
  exact ⟨y,⟨inside _ _ b,z⟩,e⟩

#print axioms standard_trace
#print axioms mandatory
#print axioms isolated_reduction
#print axioms density_iff
#print axioms minimal_density_iff
#print axioms exact_density_iff
end LangtonsAnt.Pigment.Strata
