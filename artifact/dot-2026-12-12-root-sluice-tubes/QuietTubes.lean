import QuietQuadratic

/-!
# Finitely many initial marks give a common threshold

On a signed side take R beyond the initial support and head.
At every snapshot n with head coordinate strictly beyond R+K,
the K immediately preceding stripes satisfy the quadratic bound.
An unbounded signed projection thus gives arbitrarily late such
windows, not a bound at every sufficiently late time.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (High axis sign)
open BoardTrace (coord)

variable {s : State} {b up : Bool} {n K A : Nat}

theorem cutoff (hs : FiniteSupport s.board) (b up : Bool) :
    ∃ R : Int, ∀ n K : Nat, R+(K:Int)<axis s b up n → Clear s b up n K := by
  obtain ⟨R,hr⟩ := Loans.clean hs b up 0
  refine ⟨max R (axis s b up 0),?_⟩
  intro n K hn
  refine ⟨by omega,?_⟩
  intro X hx
  obtain ⟨d,_,hd,rfl⟩ := mem_trail.mp hx
  exact (hr _ (by rw [signed_back];omega)).1

theorem ray (hs : FiniteSupport s.board) (b up : Bool) :
    ∃ R : Int, ∀ n K : Nat, R+(K:Int)<axis s b up n → 4*K*(K+3)≤mass s b up n K := by
  obtain ⟨R,hr⟩ := cutoff hs b up
  exact ⟨R,fun n K hn => quadratic (hr n K hn)⟩

theorem cofinal (hs : FiniteSupport s.board) (hu : High s b up) (A K : Nat) :
    ∃ n, A+2*K+4≤n ∧ Clear s b up n K ∧ 4*K*(K+3)≤mass s b up n K := by
  obtain ⟨R,hr⟩ := cutoff hs b up
  obtain ⟨n,hn,hh⟩ := Loans.late hu (R+(K:Int)) (A+2*K+4)
  exact ⟨n,by omega,hr _ _ hh,quadratic (hr _ _ hh)⟩

theorem late_window (hs : FiniteSupport s.board) (hu : High s b up) (A K : Nat) :
    ∃ a≥A, ∃ L : List Int, L.Nodup ∧ L.length=K ∧
      4*K*(K+3)≤area (slab s b L) a (a+4*K+10) := by
  obtain ⟨n,hn,_,hm⟩ := cofinal hs hu A K
  refine ⟨n-(2*K+4),by omega,lanes s b up n K,distinct _ _ _,?_,?_⟩
  · unfold lanes
    have hh (C : Int) (up : Bool) (K : Nat) : (trail C up K).length=K := by
      induction K with
      | zero => rfl
      | succ K ih => rw [trail,List.length_cons,ih]
    exact hh _ _ _
  · rw [show n-(2*K+4)+4*K+10=n+2*K+6 by omega]
    exact hm

theorem finite_window (f : FiniteState) (hu : High f.toState b up) (A K : Nat) :
    ∃ a≥A, 4*K*(K+3)≤area (fun m => (f.run m).black.length) a (a+4*K+10) := by
  obtain ⟨n,hn,hc,_⟩ := cofinal f.finiteSupport hu A K
  refine ⟨n-(2*K+4),by omega,?_⟩
  rw [show n-(2*K+4)+4*K+10=n+2*K+6 by omega]
  exact population _ hc

end LangtonsAnt.BlackCountBound.Sluice.Tubes
