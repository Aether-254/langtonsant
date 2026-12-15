import CalyxLower

/-!
# One-sided finite witness search for the growth cut

The search uses a positive finding only. Failure up to a fuel is
not evidence that no larger witness exists.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 1000000
variable {p q k n : Nat}

def faster (p q k : Nat) : Bool := decide (q^k*L k<p^k)

def search (p q fuel : Nat) : Bool := (List.range fuel).any (faster p q)

theorem finite (p q fuel : Nat) :
    search p q fuel=true ↔ ∃ k<fuel, q^k*L k<p^k := by
  simp [search,faster]

theorem found (p q : Nat) : (∃ fuel, search p q fuel=true) ↔ Above p q := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨r,_,a⟩ := (finite _ _ _).mp h
    exact ⟨r,a⟩
  rintro ⟨r,a⟩
  exact ⟨r+1,(finite _ _ _).mpr ⟨r,Nat.lt_succ_self _,a⟩⟩

theorem strict (hq : 0<q) :
    (∃ fuel, search p q fuel=true) ↔ ∀ C, ∃ N, ∀ n≥N, C*(q^n*L n)<p^n :=
  (found p q).trans (upper_iff hq)

theorem certain (hq : 0<q) (h : faster p q k=true) (C : Nat)
    (a : threshold q k C≤n) : C*(q^n*L n)<p^n :=
  damp hq (of_decide_eq_true h) C a

theorem endpoints :
    (p^2*47≤106*q^2 → ∀ f, search p q f=false) ∧
    (17*q<10*p → ∃ f, search p q f=true) := by
  constructor
  · intro a f
    exact Bool.eq_false_iff.mpr fun h => not_above a ((found _ _).mp ⟨f,h⟩)
  exact fun h => (found _ _).mpr (upper h)

#print axioms finite
#print axioms found
#print axioms strict
#print axioms certain
#print axioms endpoints
end LangtonsAnt.Pigment.Calyx
