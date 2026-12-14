import LoopMonitor

/-!
# A uniform gap from a finite bad-prefix test

If every start has a failing prefix of length at most M, it pays at
least one whole unit of deficit on each such block. At most M-1 queries
at the end and a possible initial delay are left uncontrolled.
-/

namespace LangtonsAnt.RangePower.Root
open Occupation (count)
noncomputable section

def Through (s : State) (p : Point) (c L M : Nat) : Prop :=
  ∀ k ≤ M, c*k ≤ L * visits s k p

def Forever (s : State) (p : Point) (c L : Nat) : Prop :=
  ∀ k, c*k ≤ L * visits s k p

def Gap (s : State) (p : Point) (c L : Nat) : Prop :=
  ∃ D N : Nat, 0 < D ∧ ∀ T, ∀ n ≥ N, D*(L*count s T n p) + n ≤ D*(c*n)

def UniformGap (c L : Nat) : Prop :=
  ∃ D N : Nat, 0 < D ∧ ∀ s p, ∀ n ≥ N, D*(L*visits s n p) + n ≤ D*(c*n)

def remainder (L M U : Nat) := M*(L*U) + U + M*(L*M) + M

variable {s : State} {p : Point} {c L M U n : Nat}

theorem start (hc : 0 < c) (hm : 0 < M) (h : Through s p c L M) : s.pos=p := by
  apply Classical.byContradiction
  intro hn
  have hv : visits s 1 p = 0 := by
    simp [visits,DiagonalStrip.visitTimes,List.range_succ,hn]
  have hh := h 1 hm
  rw [hv,Nat.mul_zero,Nat.mul_one] at hh
  omega

theorem split (s : State) (p : Point) (k m : Nat) :
    visits s (k+m) p = visits s k p + visits (run s k) m p := by
  simp only [visits,Mouth.visits_eq]
  exact Picket.Mesh.tally_add _ _ _ _

private theorem join {k t V W E : Nat}
    (h₀ : M*(L*V) + k ≤ M*(c*k))
    (h₁ : M*(L*W) + t ≤ M*(c*t) + E) :
    M*(L*(V+W)) + (k+t) ≤ M*(c*(k+t)) + E := by
  simp only [Nat.mul_add]
  omega

private theorem tiled (h : ∀ T, ¬Through (run s T) p c L M) (n : Nat) :
    M*(L*visits s n p) + n ≤ M*(c*n) + (M*(L*M) + M) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n < M
    · have hu := Nat.mul_le_mul_left M (Nat.mul_le_mul_left L
        (Nat.le_trans (Patch.visits_le_length s n p) (Nat.le_of_lt hn)))
      omega
    have hf := h 0
    rw [run_zero] at hf
    simp only [Through,Classical.not_forall,Nat.not_le] at hf
    obtain ⟨k,hk,he⟩ := hf
    have hpos : 0 < k := by
      apply Nat.lt_of_not_ge
      intro hu
      rw [show k=0 by omega,Nat.mul_zero] at he
      omega
    have hh := Nat.mul_le_mul_left M (show L*visits s k p + 1 ≤ c*k from he)
    rw [Nat.mul_add,Nat.mul_one] at hh
    have hu := ih (n-k) (by omega) (s:=run s k) (by
      intro T
      rw [←run_add]
      exact h _)
    have ht := join (k:=k) (V:=visits s k p) (by omega) hu
    rw [←split,Nat.add_sub_of_le (by omega : k ≤ n)] at ht
    exact ht

theorem budget (h : ∀ T ≥ U, ¬Through (run s T) p c L M) (n : Nat) :
    M*(L*visits s n p) + n ≤ M*(c*n) + remainder L M U := by
  unfold remainder
  by_cases hn : n < U
  · have hu := Nat.mul_le_mul_left M (Nat.mul_le_mul_left L
      (Nat.le_trans (Patch.visits_le_length s n p) (Nat.le_of_lt hn)))
    omega
  have hu := tiled (s:=run s U) (p:=p) (c:=c) (L:=L) (M:=M) (by
    intro T
    rw [←run_add]
    exact h _ (by omega)) (n-U)
  have ht := Nat.mul_le_mul_left M (Nat.mul_le_mul_left L (Patch.visits_le_length s U p))
  have hv := Nat.mul_le_mul_left M (Nat.mul_le_mul_left c (show n-U ≤ n by omega))
  have he := split s p U (n-U)
  rw [Nat.add_sub_of_le (by omega : U ≤ n)] at he
  rw [he,Nat.mul_add,Nat.mul_add M (L*_)]
  omega

theorem strict (h : ∀ T ≥ U, ¬Through (run s T) p c L M)
    (hn : 2 * remainder L M U ≤ n) :
    2*M * (L*visits s n p) + n ≤ 2*M * (c*n) := by
  have he := budget h n
  rw [Nat.mul_assoc,Nat.mul_assoc 2 M (c*n)]
  omega

theorem gap_of_test (hm : 0 < M) (h : ∀ T ≥ U, ¬Through (run s T) p c L M) :
    Gap s p c L := by
  refine ⟨2*M,2*remainder L M U,by omega,?_⟩
  intro T n hn
  exact strict (s:=run s T) (fun k hk => by rw [←run_add];exact h _ (by omega)) hn

theorem uniform_of_test (hm : 0 < M) (h : ∀ s p, ¬Through s p c L M) :
    UniformGap c L := by
  refine ⟨2*M,2*remainder L M 0,by omega,?_⟩
  intro s p n hn
  exact strict (fun _ _ => h _ _) hn

end
end LangtonsAnt.RangePower.Root
