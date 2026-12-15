import CalyxPower
import CalyxTree

/-!
# Strict upper rates are finitely witnessed

For a positive rational p/q, one strict block bound is equivalent
to eventual domination of the language by (p/q)^n divided by
any fixed positive constant. No equality decision is implied.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 1000000
variable {p q k n m r : Nat}

abbrev L (n : Nat) := (Prism.tree n).length

def Above (p q : Nat) := ∃ k, q^k*L k<p^k

theorem binary (n : Nat) : L n≤2^n := by
  have a := Gloss.ceiling n n
  rw [Gloss.full (Nat.le_refl _)] at a
  exact a

theorem remainder (hq : 0<q) (h : q^k*L k<p^k)
    (l : r<k) (C : Nat) (a : (C*(2*q)^k)*(q^k*L k)<m) :
    C*(q^(k*m+r)*L (k*m+r)) < p^(k*m+r) := by
  have hp : 0<p := by
    by_cases e : p=0
    · rw [e,Nat.zero_pow (by omega)] at h
      omega
    omega
  have v : q^r*L r≤(2*q)^k := by
    calc
      _ ≤ q^r*2^r := Nat.mul_le_mul_left _ (binary _)
      _ = (2*q)^r := by rw [Nat.mul_pow,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have b : L (k*m+r)≤(L k)^m*L r :=
    Nat.le_trans (product _ _) (Nat.mul_le_mul_right _ (iterate _ _))
  calc
    _ ≤ C*(q^(k*m+r)*((L k)^m*L r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
    _ = (C*(q^r*L r))*(q^k*L k)^m := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_pow]
      ac_rfl
    _ ≤ (C*(2*q)^k)*(q^k*L k)^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v)
    _ < (p^k)^m := amplify h a
    _ ≤ _ := by rw [←Nat.pow_mul];exact Nat.pow_le_pow_right hp (by omega)

def threshold (q k C : Nat) := ((C*(2*q)^k)*(q^k*L k)+1)*k

theorem damp (hq : 0<q) (h : q^k*L k<p^k) (C : Nat)
    (a : threshold q k C≤n) : C*(q^n*L n)<p^n := by
  have hk : 0<k := by
    cases k with
    | zero => exact (Nat.lt_irrefl 1 h).elim
    | succ i => omega
  have b := (Nat.le_div_iff_mul_le hk).mpr a
  have y := remainder hq h (Nat.mod_lt n hk) C (m:=n/k) b
  rwa [Nat.div_add_mod] at y

theorem upper_iff (hq : 0<q) :
    Above p q ↔ ∀ C, ∃ N, ∀ n≥N, C*(q^n*L n)<p^n := by
  constructor
  · rintro ⟨k,b⟩ C
    exact ⟨threshold q k C,fun _ => damp hq b C⟩
  intro z
  obtain ⟨N,a⟩ := z 1
  have b := a N (Nat.le_refl N)
  rw [Nat.one_mul] at b
  exact ⟨N,b⟩

theorem lower_iff : ¬Above p q ↔ ∀ n, p^n≤q^n*L n := by
  simp [Above]

theorem upper (h : 17*q<10*p) : Above p q := by
  let n := 14*(17*q)+1
  have a := amplify (k:=n) (c:=14) h (Nat.lt_succ_self _)
  refine ⟨n,Nat.lt_of_mul_lt_mul_left (a:=10^n) ?_⟩
  calc
    _ = (10^n*L n)*q^n := by ac_rfl
    _ ≤ (14*17^n)*q^n := Nat.mul_le_mul_right _ (exponential n)
    _ = 14*(17*q)^n := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ < (10*p)^n := a
    _ = _ := Nat.mul_pow ..

#print axioms binary
#print axioms remainder
#print axioms damp
#print axioms upper_iff
#print axioms lower_iff
#print axioms upper
end LangtonsAnt.Pigment.Calyx
