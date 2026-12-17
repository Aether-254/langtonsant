import SnowWake
import SnowRail

/-!
# One- and two-letter suffixes of the actual predecessor reads

Indices below are projections from Hail.cards. No assumption
is made that the predecessor itself was a first visit.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake
open Survey Hail Late

variable {s : State} {T n : Nat}

private theorem tail0 (s : State) (i : Nat) : Tail s i [] :=
  ⟨i,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem one (s : State) (i n : Nat) :
    5*gain s (i+1) n+hold s (i+1+n) ≤
      3*n+6*marks s (i+1) n+(if readColor s i then 7 else 9)+hold s (i+1) := by
  have h := (tail0 s i).extend
  cases hc : readColor s i with
  | false =>
    rw [hc] at h
    have hs : Seed [false] 9 := seed_at ⟨7,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
    exact start_at hs h n
  | true =>
    rw [hc] at h
    have hs : Seed [true] 7 := seed_at ⟨8,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
    exact start_at hs h n

theorem two (ht : 2≤T) (s : State) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤ 3*n+6*marks s T n+7+hold s T := by
  obtain ⟨i,rfl⟩ : ∃ i, T=i+2 := ⟨T-2,by omega⟩
  cases hc : readColor s (i+1) with
  | true =>
    have h := one s (i+1) n
    rw [hc] at h
    exact h
  | false =>
    have h := (tail0 s i).extend.extend
    rw [hc] at h
    cases h₀ : readColor s i with
    | false =>
      rw [h₀] at h
      have hs : Seed [false,false] 7 := seed_at ⟨12,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      exact start_at hs h n
    | true =>
      rw [h₀] at h
      have hs : Seed [true,false] 5 := seed_at ⟨31,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      have hh := start_at hs h n
      rw [show i+1+1=i+2 by omega] at hh
      omega

theorem positive (s : State) (ht : 0<T) (n : Nat) :
    5*gain s T n≤3*n+6*marks s T n+9 := by
  have hb := budget s T
  by_cases hl : 2≤T
  · have := two hl s n
    omega
  rw [show T=1 by omega] at hb ⊢
  cases hc : readColor s 0 with
  | true =>
    have h := one s 0 n
    rw [hc] at h
    change 5*gain s 1 n+hold s (1+n)≤3*n+6*marks s 1 n+7+hold s 1 at h
    omega
  | false =>
    have hv : reach s 1=1 := rfl
    have hw : white s 1=1 := by
      rw [show 1=0+1 by rfl,white_step,tick,hc] <;> rfl
    have := direct s (1+n)
    have := balance s 1 n
    unfold gain
    omega

theorem all (s : State) (T n : Nat) :
    5*gain s T n≤3*n+6*marks s T n+11 := by
  cases T with
  | zero =>
    have := direct s (0+n)
    have := balance s 0 n
    have : reach s 0=0 := rfl
    have : white s 0=0 := rfl
    unfold gain
    omega
  | succ i =>
    have := positive s (show 0<i+1 by omega) n
    omega

theorem quiet (ht : 2≤T) (h : ∀ i, T≤i → i<T+n → ¬ExceptionAt s i) :
    5*gain s T n≤3*n+6*marks s T n+7 := by
  have := two ht s n
  have := stationary h
  omega

theorem settled (ht : 2≤T) (h : ∀ i, T≤i → i<T+n → Safe s i) :
    5*gain s T n≤3*n+7 := by
  have he := quiet ht (s:=s) (n:=n) (fun i hi hj e => e.2.2 (h i hi hj e.1))
  rw [mark_free h] at he
  omega

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 5*gain s T n≤3*n+7 := by
  obtain ⟨M,h⟩ := Late.cutoff hf
  exact ⟨max M 2,fun T ht _ => settled (by omega) (fun i hi _ => h i (by omega))⟩

#print axioms one
#print axioms two
#print axioms positive
#print axioms all
#print axioms quiet
#print axioms settled
#print axioms eventual
end LangtonsAnt.Oblique.Clock.Snow.Wake

/-!
# Optimal intercepts for all windows and positive starts

Both witnesses are windows on one finite seed, the blank
board facing north. The inequalities apply without any
support restriction.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake
open Survey

def Law (U C : Nat) : Prop :=
  ∀ (s : State) T n, U≤T → 5*gain s T n≤3*n+6*marks s T n+C

def FiniteLaw (U C : Nat) : Prop :=
  ∀ (s : State) T n, FiniteSupport s.board → U≤T →
    5*gain s T n≤3*n+6*marks s T n+C

variable {U C : Nat}

theorem witness :
    ∃ f : FiniteState, f.black=[] ∧
    gain f.toState 0 8=7 ∧ marks f.toState 0 8=0 ∧
    gain f.toState 1 7=6 ∧ marks f.toState 1 7=0 := by
  let f := Rail.evenLine 0
  have hv : reach f.toState 8=7 := (Rail.even 0).2.2.2.1
  have hb : ∀ p, f.toState.board p=true → p∈f.black := fun _ h => of_decide_eq_true h
  have hm (T n : Nat) : marks f.toState T n=0 :=
    Nat.eq_zero_of_le_zero (mark_bound hb T n)
  refine ⟨f,rfl,?_,hm _ _,?_,hm _ _⟩
  · change reach f.toState 8-0=7
    omega
  · change reach f.toState 8-1=6
    omega

theorem sharp (hu : U≤1) : Law U C ↔ 11≤C+2*U := by
  constructor
  · intro h
    obtain ⟨f,_,h₀,h₁,h₂,h₃⟩ := witness
    by_cases he : U=0
    · have := h f.toState 0 8 (by omega)
      omega
    have := h f.toState 1 7 hu
    omega
  intro h s T n ht
  by_cases he : U=0
  · have := all s T n
    omega
  have := positive s (show 0<T by omega) n
  omega

theorem finite_sharp (hu : U≤1) : FiniteLaw U C ↔ 11≤C+2*U := by
  constructor
  · intro h
    obtain ⟨f,_,h₀,h₁,h₂,h₃⟩ := witness
    have hf : FiniteSupport f.toState.board := ⟨f.black,fun _ e => of_decide_eq_true e⟩
    by_cases he : U=0
    · have := h f.toState 0 8 hf (by omega)
      omega
    have := h f.toState 1 7 hf hu
    omega
  exact fun h s T n _ => (sharp hu).mpr h s T n

#print axioms witness
#print axioms sharp
#print axioms finite_sharp
end LangtonsAnt.Oblique.Clock.Snow.Wake
