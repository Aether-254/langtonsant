import QuietScene

/-!
# Scar/return trichotomy on one phase of an unbounded side

In the selected phase: at least two permanent writes; exactly
one and arbitrarily late deep returns; or zero and arbitrarily
late paired deep returns. These alternatives are exhaustive for
the selected phase, without any assumption of Pale or escape.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Scars (Scar)
open Loans (Fresh High axis sign Bracket)
open BoardTrace (coord)

variable {s : State} {b up : Bool} {X : Int} {r A : Nat}

theorem paired (h : Rich s b X r) (he : NoneAt s b X r) (A : Nat) :
    Bracket s b X r A := by
  obtain ⟨T,ht⟩ := expires s A
  obtain ⟨n,i,k,hn,hd,hc,hp,hr,hi,hk⟩ := h (T+A)
  have hs := he i ⟨hp.left,hr⟩
  have hu := he k ⟨hp.right,hp.residue.symm.trans hr⟩
  obtain ⟨j,hj⟩ := repay hi (Loans.remote hc hp.left) hs
  obtain ⟨l,hl⟩ := repay hk (Loans.remote hc hp.right) hu
  exact ⟨n,i,k,j,l,⟨hp,Loans.matching hp hj hl,hj,hl⟩,hr,
    ht n (by omega) i hi hs,ht n (by omega) k hk hu,by omega⟩

theorem incoming (h : Rich s b X r) (he : ¬Twin s b X r) (A : Nat) :
    Incoming s b X r A := by
  obtain ⟨T,ht⟩ := expires s A
  obtain ⟨n,i,k,hn,hd,hc,hp,hr,hi,hk⟩ := h (T+A)
  by_cases hs : Scar s i
  · have hu : ¬Scar s k := fun hh => he ⟨i,k,hp,hr,hs,hh⟩
    obtain ⟨l,hl⟩ := repay hk (Loans.remote hc hp.right) hu
    exact ⟨n,k,l,hc,by omega,ht n (by omega) k hk hu,
      ⟨hp.right,hp.residue.symm.trans hr⟩,hl⟩
  obtain ⟨j,hj⟩ := repay hi (Loans.remote hc hp.left) hs
  exact ⟨n,i,j,hc,by omega,ht n (by omega) i hi hs,⟨hp.left,hr⟩,hj⟩

theorem trichotomy (h : Rich s b X r) : Outcome s b X r := by
  by_cases he : Twin s b X r
  · exact Or.inl he
  by_cases ht : ∃ i, At s b X r i ∧ Scar s i
  · obtain ⟨i,hi,hc⟩ := ht
    exact Or.inr (Or.inl ⟨single_of he hi hc,incoming h he⟩)
  have hu : NoneAt s b X r := fun i hi hc => ht ⟨i,hi,hc⟩
  exact Or.inr (Or.inr ⟨hu,paired h hu⟩)

theorem stripe (hu : High s b up) (hf : Fresh s b X)
    (hx : axis s b up 0<sign up X) : ∃ r<4, Rich s b X r ∧ Outcome s b X r := by
  obtain ⟨r,hr,hh⟩ := select hu hf hx
  exact ⟨r,hr,hh,trichotomy hh⟩

theorem ray (hs : FiniteSupport s.board) (hu : High s b up) :
    ∃ R : Int, ∀ X, R<sign up X → ∃ r<4, Rich s b X r ∧ Outcome s b X r := by
  obtain ⟨R,hr⟩ := Loans.clean hs b up 0
  exact ⟨R,fun X hx => stripe hu (hr X hx).1 (hr X hx).2.1⟩

theorem contrary (hs : FiniteSupport s.board) (hu : High s b up)
    (hn : ¬Scars.Frequent s) :
    ∃ R : Int, ∀ X, R<sign up X → Loans.Repeats s b X := by
  have hh : ∃ A, ∀ i, A≤i → ¬Scar s i := by
    apply Classical.byContradiction
    intro hf
    apply hn
    intro A
    apply Classical.byContradiction
    intro he
    exact hf ⟨A,fun i hi hq => he ⟨i,hi,hq⟩⟩
  obtain ⟨A,ha⟩ := hh
  obtain ⟨R,hr⟩ := Loans.clean hs b up A
  refine ⟨R,?_⟩
  intro X hx
  obtain ⟨hf,hx',ht⟩ := hr X hx
  obtain ⟨r,hr,hu⟩ := select hu hf hx'
  have he : NoneAt s b X r := fun i hi => ha i (Nat.le_of_lt (ht i hi.1))
  exact ⟨r,hr,paired hu he⟩

theorem low (hs : FiniteSupport s.board) (hu : High s b up)
    (hn : ¬Scars.Growth s) :
    ∃ R : Int, ∀ X, R<sign up X → Loans.Repeats s b X :=
  contrary hs hu (fun h => hn (Scars.grows h))

end LangtonsAnt.BlackCountBound.Sluice.Triad
