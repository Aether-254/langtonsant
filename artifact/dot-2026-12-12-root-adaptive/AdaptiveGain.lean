import AdaptiveCut

/-!
# Exact local discrepancy and a strict uniform slope

For positive b, d=floor(K/b)+1 suffices. A bounded additive
discrepancy for adaptive lists forces a strictly smaller asymptotic
slope, with one explicit denominator and onset for every state.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s : State} {n d m a b K C V : Nat} {A : List Point}

def stepSize (b K : Nat) := K/b+1
def quota (m b K : Nat) := cap m (stepSize b K)
def coeff (m a b K : Nat) := a*quota m b K + (b*stepSize b K-K)
def onset (m a b K : Nat) := 2*(a*(b*quota m b K*stepSize b K))
def horizon (m a b K : Nat) := (a*quota m b K-K)/b

def Valid (m a b K : Nat) : Prop :=
  ∀ s A, A.length≤m → ∀ n, a*inside A s n ≤ b*n+K

def Short (m a b K : Nat) : Prop :=
  ∀ s A, A.length≤m → ∀ n≤horizon m a b K, a*inside A s n ≤ b*n+K

def Uniform (m a b : Nat) : Prop :=
  ∃ D N : Nat, 0<D ∧ ∀ s A, A.length≤m →
    ∀ n≥N, D*(a*inside A s n)+n ≤ D*(b*n)

theorem step_le (hb : 0<b) (K : Nat) : K<b*stepSize b K := by
  rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul hb]
  exact Nat.lt_succ_self _

theorem short_iff (hb : 0<b) : Short m a b K ↔ Valid m a b K := by
  constructor
  · intro hs s A hm n
    apply (surgery (Nat.succ_pos (K/b)) (Nat.le_of_lt (step_le hb K)) hm ?_).1
    intro i t _ ht
    apply hs _ _ hm
    rw [horizon,Nat.le_div_iff_mul_le hb,Nat.mul_comm]
    change b*t+K < a*quota m b K at ht
    omega
  · exact fun h s A hm n _ => h s A hm n

theorem Valid.strong (h : Valid m a b K) (hb : 0<b)
    (s : State) (hm : A.length≤m) (n : Nat) :
    coeff m a b K*inside A s n ≤ b*quota m b K*n + b*quota m b K*stepSize b K :=
  improve (Nat.succ_pos _) (Nat.le_of_lt (step_le hb K)) hm h s n

theorem Valid.strict (h : Valid m a b K) (hb : 0<b)
    (s : State) (hm : A.length≤m) (hn : onset m a b K ≤ n) :
    2*coeff m a b K*(a*inside A s n)+n ≤ 2*coeff m a b K*(b*n) := by
  have ht := Nat.mul_le_mul_left a (h.strong hb s hm n)
  have he := step_le hb K
  have hc := Nat.le_mul_of_pos_left (b*n) (show 0<b*stepSize b K-K by omega)
  have hu := Nat.le_mul_of_pos_left n hb
  rw [Nat.mul_add,Nat.mul_left_comm a (coeff m a b K),
    Nat.mul_assoc b (quota m b K) n,Nat.mul_left_comm b (quota m b K),
    ←Nat.mul_assoc a (quota m b K)] at ht
  unfold onset at hn
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (coeff m a b K) (b*n),coeff,Nat.add_mul _ _ (b*n)]
  unfold coeff at ht
  omega

theorem affine_iff (hb : 0<b) :
    Uniform m a b ↔ ∃ K, Valid m a b K := by
  constructor
  · rintro ⟨D,N,hd,h⟩
    refine ⟨a*N,?_⟩
    intro s A hm n
    by_cases hn : N≤n
    · exact Nat.le_trans (Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.le_add_right _ _) (h s A hm n hn)) hd) (Nat.le_add_right _ _)
    · have ht := Phase.complement A s n
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : inside A s n≤N))
        (Nat.le_add_left _ _)
  · rintro ⟨K,h⟩
    refine ⟨2*coeff m a b K,onset m a b K,?_,fun s _ hm _ => h.strict hb s hm⟩
    have := step_le hb K
    unfold coeff
    omega

end
end LangtonsAnt.RangePower.Root.Adaptive
