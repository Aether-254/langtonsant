import RelayDemand
import GuideStandard

/-!
# Matching upper bound by retaining the latest positive pair

On the promise of a standard tail, the exact earliest entrance is
no harder to learn than any valid (possibly nonminimal) entrance.
-/
namespace LangtonsAnt.Pigment.Relay
open Ledger Guide
set_option maxHeartbeats 0
variable {r : Check} {a : Observer} {C K B : Nat} {f : FiniteState}

def earliest (r : Check) : Observer := fun xs => (retain r xs).1

def Exact (a : Observer) (C : Nat) : Prop :=
  ∀ f : FiniteState, Input C f →
    ∃ t, Earliest f.toState (t,104) ∧ Settles (output a f) t

def Budget (a : Observer) (C K B : Nat) : Prop :=
  ∀ f : FiniteState, Input C f → ∀ n≥K,
    changes (output a f) n≤changes (output a f) K+B

theorem Exact.learns (h : Exact a C) : Learns a C := by
  intro f u
  obtain ⟨t,b,s⟩ := h f u
  exact ⟨t,b.1.2,s⟩

theorem solve (e : Accurate r) (C : Nat) : Exact (earliest r) C := by
  rintro f ⟨_,_,_,_,s⟩
  have h : Guide.Exists f.toState := by
    obtain ⟨t,v,_,b⟩ := s
    exact ⟨(t,104),show 0<104 from by decide,v,b.1⟩
  obtain ⟨⟨t,p⟩,q,n,w⟩ := positive_rule (r:=r) e h
  have u : p=104 := standard_min q s
  subst p
  exact ⟨t,q,n,fun i l => congrArg Prod.fst (w i l)⟩

theorem bounded (e : Accurate r) (u : C≤B) (K : Nat) : Budget (earliest r) C K B := by
  rintro f ⟨_,z,_⟩ n _
  have b := Nat.le_trans (postprocess (kept r f) Prod.fst n) (retain_cap e f n)
  exact Nat.le_trans b (by omega)

theorem lower (w : Learns a C) (b : Budget a C K B) : C≤B := by
  obtain ⟨f,n,h,⟨u,p⟩,_⟩ := adversary w K
  have h := b f h n u
  omega

theorem minimax (e : Accurate r) (C K B : Nat) :
    (∃ a, Learns a C ∧ Budget a C K B) ↔ C≤B := by
  constructor
  · rintro ⟨a,h,b⟩
    exact lower h b
  exact fun u => ⟨earliest r,(solve e C).learns,bounded e u K⟩

theorem minimax_exact (e : Accurate r) (C K B : Nat) :
    (∃ a, Exact a C ∧ Budget a C K B) ↔ C≤B := by
  constructor
  · rintro ⟨a,h,b⟩
    exact lower h.learns b
  exact fun u => ⟨earliest r,solve e C,bounded e u K⟩

#print axioms solve
#print axioms bounded
#print axioms lower
#print axioms minimax
#print axioms minimax_exact
end LangtonsAnt.Pigment.Relay
