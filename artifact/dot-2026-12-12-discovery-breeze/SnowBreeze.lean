import SnowSquallFixed

/-!
# Supporting lines through the three-discovery contact

The proof keeps the doubled loss as a sum of nonnegative
terms. This handles both the critical slope and all zero
coefficients without division.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breeze
open Survey

def floorPrice (p q : Nat) := 3*(p-q)

def Touch (p q n v : Nat) : Prop :=
  if p≤q then
    (p=q ∨ n=0) ∧ (p=0 ∨ v=n)
  else
    (3*p=5*q ∨ v=n) ∧ 5*v=3*n+6

variable {s : State} {p q n v C : Nat}

theorem loss (ha : 3*p≤5*q) (hb : q≤p) (hv : v≤n) (hc : 5*v≤3*n+6) :
    2*(q*n+floorPrice p q)=2*(p*v)+(5*q-3*p)*(n-v)+(p-q)*(3*n+6-5*v) := by
  let a := 5*q-3*p
  let b := p-q
  have e₁ (r : Nat) : a*r+3*(p*r)=5*(q*r) := by
    have h := congrArg (fun z => z*r) (Nat.sub_add_cancel ha)
    change (a+3*p)*r=5*q*r at h
    rwa [Nat.add_mul,Nat.mul_assoc 3 p r,Nat.mul_assoc 5 q r] at h
  have e₂ (r : Nat) : b*r+q*r=p*r := by
    rw [←Nat.add_mul]
    unfold b
    rw [Nat.sub_add_cancel hb]
  have e₃ := congrArg (fun z => a*z) (Nat.sub_add_cancel hv)
  change a*(n-v+v)=a*n at e₃
  rw [Nat.mul_add] at e₃
  have e₄ := congrArg (fun z => b*z) (Nat.sub_add_cancel hc)
  change b*(3*n+6-5*v+5*v)=b*(3*n+6) at e₄
  rw [Nat.mul_add,Nat.mul_left_comm b 5 v,Nat.mul_add,Nat.mul_left_comm b 3 n,
    Nat.mul_comm b 6] at e₄
  change 2*(q*n+3*b)=2*(p*v)+a*(n-v)+b*(3*n+6-5*v)
  have := e₁ v
  have := e₁ n
  have := e₂ v
  have := e₂ n
  omega

theorem bound (ha : 3*p≤5*q) (hv : v≤n) (hc : 5*v≤3*n+6) :
    p*v≤q*n+floorPrice p q ∧
    (p*v=q*n+floorPrice p q ↔ Touch p q n v) := by
  by_cases hb : p≤q
  · have e : q*n=p*v+(q-p)*n+p*(n-v) := by
      have h := congrArg (fun z => p*z) (Nat.sub_add_cancel hv)
      change p*(n-v+v)=p*n at h
      rw [Nat.mul_add] at h
      have g := congrArg (fun z => z*n) (Nat.sub_add_cancel hb)
      change (q-p+p)*n=q*n at g
      rw [Nat.add_mul] at g
      omega
    have h₁ : (q-p)*n=0 ↔ p=q ∨ n=0 := by rw [Nat.mul_eq_zero];omega
    have h₂ : p*(n-v)=0 ↔ p=0 ∨ v=n := by rw [Nat.mul_eq_zero];omega
    rw [Touch,ite_eq_left hb,←h₁,←h₂]
    unfold floorPrice
    omega
  have hl := loss ha (by omega) hv hc
  have h₁ : (5*q-3*p)*(n-v)=0 ↔ 3*p=5*q ∨ v=n := by rw [Nat.mul_eq_zero];omega
  have h₂ : (p-q)*(3*n+6-5*v)=0 ↔ 5*v=3*n+6 := by rw [Nat.mul_eq_zero];omega
  rw [Touch,ite_eq_right hb,←h₁,←h₂]
  omega

theorem strict (ha : 3*p<5*q) (hb : q<p) :
    Touch p q n v ↔ n=3 ∧ v=3 := by
  rw [Touch,ite_eq_right (show ¬p≤q by omega)]
  omega

#print axioms loss
#print axioms bound
#print axioms strict
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breeze

/-!
# Exact eventual tariff on one fixed finite trajectory
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Breeze
open Survey Squall

def Pays (s : State) (p q C : Nat) : Prop :=
  ∃ M, ∀ T, M≤T → ∀ n, p*gain s T n≤q*n+C

variable {s : State} {p q C : Nat}

theorem contacts (hf : FiniteSupport s.board) (ha : 3*p≤5*q) :
    ∃ M, ∀ T, M≤T → ∀ n,
      p*gain s T n≤q*n+floorPrice p q ∧
      (p*gain s T n=q*n+floorPrice p q ↔ Touch p q n (gain s T n)) := by
  obtain ⟨M,h⟩ := Windward.eventual hf
  exact ⟨M,fun T ht n => bound ha (price s T n) (h T ht n)⟩

theorem necessary (hf : FiniteSupport s.board) (h : Pays s p q C) :
    3*p≤3*q+C := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨T,hT,hv,_⟩ := bursts hf M
  have he := hM T (Nat.le_of_lt hT) 3
  rw [hv,Nat.mul_comm p 3,Nat.mul_comm q 3] at he
  exact he

theorem diagram (hf : FiniteSupport s.board) (ha : 3*p≤5*q) :
    Pays s p q C ↔ 3*p≤3*q+C := by
  refine ⟨necessary hf,?_⟩
  intro hc
  obtain ⟨M,h⟩ := contacts hf ha
  refine ⟨M,?_⟩
  intro T ht n
  have := (h T ht n).1
  unfold floorPrice at this
  omega

theorem cofinal_touch (hf : FiniteSupport s.board) (p q M : Nat) :
    ∃ T n, M<T ∧ p*gain s T n=q*n+floorPrice p q := by
  by_cases hh : p≤q
  · refine ⟨M+1,0,by omega,?_⟩
    simp [gain,floorPrice,Nat.sub_eq_zero_of_le hh]
  obtain ⟨T,hT,hv,_⟩ := bursts hf M
  refine ⟨T,3,hT,?_⟩
  rw [hv,Nat.mul_comm p 3,Nat.mul_comm q 3]
  unfold floorPrice
  omega

#print axioms contacts
#print axioms necessary
#print axioms diagram
#print axioms cofinal_touch
end LangtonsAnt.Oblique.Clock.Snow.Wake.Breeze
