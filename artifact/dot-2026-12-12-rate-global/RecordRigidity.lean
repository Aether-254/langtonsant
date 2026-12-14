import RecordLag

/-!
# Uniform mean rigidity across all initial enclosures

For every error reciprocal k, there is a common positive lag Q such
that on every sufficiently long interval, the observed signal differs
from its Q-shift at fewer than one in k ticks. No preceding or future
witness is assumed. Moreover each positive multiple jQ satisfies the
same rate, with the finite endpoint allowance depending on j.
-/
namespace LangtonsAnt.FinitePassage.Span
open Signal

def sharedLag : Nat → Nat
  | 0 => 1
  | L+1 => (L+1)*sharedLag L

theorem shared_pos (L : Nat) : 0<sharedLag L := by
  induction L with
  | zero => exact Nat.zero_lt_one
  | succ L ih => rw [sharedLag];exact Nat.mul_pos (by omega) ih

theorem shared_dvd {P L : Nat} (hp : 0<P) (hl : P≤L) : P∣sharedLag L := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [sharedLag]
    by_cases he : P=L+1
    · rw [he];exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem common_change {s : State} {a b c d : Int} {L Q D : Nat}
    (h : InkRectangle s a b c d) (hL : 0<L) (hD : 2*D≤recordCharge L)
    (hQ : sharedLag L∣Q) (T n : Nat) :
    D*count (change (record s a b c d) Q) T n ≤ 2*n+D*(Q+2*L) := by
  obtain ⟨P,hp⟩ := scale_lag s hL
  exact hp.change_bound (Nat.dvd_trans (shared_dvd hp.pos hp.le) hQ) h hD T n

theorem scale_exists (D : Nat) : ∃ L, 0<L ∧ 2*D≤recordCharge L := by
  let L := 2^(2^D)
  have h₁ : 2^D≤Nat.log2 L := (Nat.le_log2 (Nat.ne_of_gt (Nat.two_pow_pos _))).mpr (Nat.le_refl _)
  have h₂ : D≤Nat.log2 (Nat.log2 L) :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h₁))).mpr h₁
  exact ⟨L,Nat.two_pow_pos _,Nat.le_trans (Nat.mul_le_mul_left _ h₂) (Nat.le_max_left _ _)⟩

theorem mean_rigidity (k : Nat) :
    ∃ Q>0, ∀ R, Q∣R → ∃ N, ∀ (s : State) (a b c d : Int) (T n : Nat),
      InkRectangle s a b c d → N≤n →
      k*count (change (record s a b c d) R) T n<n := by
  obtain ⟨L,hL,hD⟩ := scale_exists (3*k)
  refine ⟨sharedLag L,shared_pos _,fun R hR => ⟨3*k*(R+2*L)+1,?_⟩⟩
  intro s a b c d T n h hn
  have he := common_change h hL hD hR T n
  rw [Nat.mul_assoc] at he
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.shared_dvd
#print axioms LangtonsAnt.FinitePassage.Span.common_change
#print axioms LangtonsAnt.FinitePassage.Span.mean_rigidity
