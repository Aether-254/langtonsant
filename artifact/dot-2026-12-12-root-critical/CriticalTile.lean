import CriticalLimit

/-!
# Bounded discrepancy on the windows of one orbit

Every sufficiently late starting state may have a different failing
prefix. The decomposition of an individual window always uses one and
the same patch. The uncontrolled initial delay costs a fixed offset.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s : State} {A : List Point} {m a b M U K D N V n : Nat}

def Along (s : State) (m a b : Nat) : Prop :=
  ∃ D N : Nat, 0<D ∧ ∀ T A, A.length≤m → ∀ n≥N,
    D*(a*inside A (run s T) n)+n ≤ D*(b*n)

def Bounded (s : State) (m a b K : Nat) : Prop :=
  ∀ T A, A.length≤m → ∀ n, a*inside A (run s T) n ≤ b*n+K

theorem relaxed (hd : 0<D) (h : ∀ n≥N, D*(a*inside A s n)+n ≤ D*(b*n))
    (n : Nat) : a*inside A s n ≤ b*n+a*N := by
  by_cases hn : N≤n
  · exact Nat.le_trans (Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.le_add_right _ _) (h _ hn)) hd) (Nat.le_add_right _ _)
  · have ht := Phase.complement A s n
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : inside A s n≤N))
      (Nat.le_add_left _ _)

theorem Bounded.strict (h : Bounded s m a b K) (hb : 0<b) (T : Nat)
    (hm : A.length≤m) (hn : onset m a b K ≤ n) :
    2*coeff m a b K*(a*inside A (run s T) n)+n ≤ 2*coeff m a b K*(b*n) := by
  have he := step_le hb K
  have hs : Local A (run s T) n m a b K (stepSize b K) := by
    intro i t _ _
    rw [←run_add]
    exact h _ _ hm _
  have ht := Nat.mul_le_mul_left a (surgery (d:=stepSize b K) (Nat.succ_pos _) (Nat.le_of_lt he) hm hs).2
  have hc := Nat.le_mul_of_pos_left (b*n) (show 0<b*stepSize b K-K by omega)
  have hu := Nat.le_mul_of_pos_left n hb
  rw [Nat.mul_add,Nat.mul_left_comm a (a*cap m (stepSize b K)+_),
    Nat.mul_assoc b (cap m (stepSize b K)) n,Nat.mul_left_comm b (cap m (stepSize b K)),
    ←Nat.mul_assoc a (cap m (stepSize b K))] at ht
  unfold onset quota at hn
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (coeff m a b K) (b*n),coeff,Nat.add_mul _ _ (b*n)]
  unfold quota
  omega

theorem along_iff (hb : 0<b) :
    Along s m a b ↔ ∃ K, Bounded s m a b K := by
  constructor
  · rintro ⟨D,N,hd,h⟩
    exact ⟨a*N,fun T A hm => relaxed hd (h T A hm)⟩
  · rintro ⟨K,h⟩
    refine ⟨2*coeff m a b K,onset m a b K,?_,fun T _ hm _ => h.strict hb T hm⟩
    have := step_le hb K
    unfold coeff
    omega

theorem tiled (h : ∀ T, ¬Tall A (run s T) a b M) (n : Nat) :
    a*inside A s n ≤ b*n+a*M := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n<M
    · have := Phase.complement A s n
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : inside A s n≤M))
        (Nat.le_add_left _ _)
    have ht := h 0
    rw [run_zero] at ht
    simp only [Tall,Classical.not_forall,Nat.not_le] at ht
    obtain ⟨k,hk,he⟩ := ht
    have hp : 0<k := by
      apply Nat.lt_of_not_ge
      intro hu
      rw [show k=0 by omega,Nat.mul_zero] at he
      omega
    have hu := ih (n-k) (by omega) (s:=run s k) (by
      intro i
      rw [←run_add]
      exact h _)
    have hw := split A s k (n-k)
    rw [Nat.add_sub_of_le (by omega : k≤n)] at hw
    have hv := Nat.mul_add b k (n-k)
    rw [Nat.add_sub_of_le (by omega : k≤n)] at hv
    rw [hw,Nat.mul_add]
    omega

theorem delayed (h : ∀ T≥U, ∀ A : List Point, A.length≤m → ¬Tall A (run s T) a b M) :
    Bounded s m a b (a*U+a*M) := by
  intro T A hm n
  by_cases hn : n<U
  · have := Phase.complement A (run s T) n
    have := Nat.mul_le_mul_left a (by omega : inside A (run s T) n≤U)
    omega
  have ht := tiled (s:=run (run s T) U) (A:=A) (a:=a) (b:=b) (M:=M)
    (fun i => by rw [←run_add,←run_add];exact h _ (by omega) _ hm) (n-U)
  have hu := Phase.complement A (run s T) U
  have := Nat.mul_le_mul_left a (by omega : inside A (run s T) U≤U)
  have := Nat.mul_le_mul_left b (by omega : n-U≤n)
  have he := split A (run s T) U (n-U)
  rw [Nat.add_sub_of_le (by omega : U≤n)] at he
  rw [he,Nat.mul_add]
  omega

end
end LangtonsAnt.RangePower.Root.Adaptive
