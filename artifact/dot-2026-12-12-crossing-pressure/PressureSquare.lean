import PressureLadder

/-!
# Square-root anti-concentration at an open cut

No upper height cap is assumed. Write C for the number of crossings
of Y and A for the number of queried positions on or above it.
If these upper queries lie in a fixed five-column strip, then

    C² + 44 C ≤ 60 A + 45.

With K exterior queries, the same estimate holds for max(C−22K,0).
Only exterior queries in the first ⌊(C−1)/12⌋ rows need be counted.
-/

namespace LangtonsAnt.Mouth
open StripFive.Leak (above debit inside)
noncomputable section
open scoped Classical

variable {X Y : Int} {s : State} {n K : Nat}

private theorem optimize (A C K m : Nat) (hm : m=(C-22*K-1)/12)
    (h : (2*m+5)*C ≤ 12*(m*m)+16*m+44*(m*K)+5*(A+1)) :
    (C-22*K)*(C-22*K) + 44*(C-22*K) ≤ 60*A+45 := by
  let d := C-22*K
  change d*d + 44*d ≤ _
  by_cases hd : d=0
  · rw [hd]
    omega
  have hl : (2*m+5)*d ≤ 12*(m*m)+16*m+5*(A+1) := by
    rw [show C=d+22*K by dsimp [d] at *; omega,Nat.mul_add (2*m+5),
      Nat.add_mul (2*m) 5 (22*K),Nat.mul_assoc 2 m (22*K),Nat.mul_left_comm m 22 K] at h
    omega
  let r := d-12*m
  have hr : 1≤r ∧ r≤12 ∧ d=12*m+r := by dsimp [r,d] at *; omega
  have hs : r*r+15≤16*r := by
    have := Nat.mul_le_mul_left (r-1) (show r≤15 by omega)
    rw [Nat.sub_mul,Nat.one_mul] at this
    omega
  rw [hr.2.2] at hl ⊢
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm m 12 m,
    Nat.mul_left_comm r 12 m,Nat.mul_comm r m] at hl ⊢
  omega

theorem localized_square
    (hK : above X Y s n ≤ above X (Y+↑((crossings Y s n-1)/12)) s n + K) :
    let E := crossings Y s n-22*K
    E*E+44*E ≤ 60*upper Y s n + 45 := by
  let m := (crossings Y s n-22*K-1)/12
  have hm := above_mono (Y:=Y+m) (Z:=Y+↑((crossings Y s n-1)/12)) X s n
    (by dsimp [m]; omega)
  apply optimize (upper Y s n) (crossings Y s n) K m rfl
  exact averaged (X:=X) (by omega)

theorem square_with_gaps (X Y : Int) (s : State) (n : Nat) :
    let E := crossings Y s n - 22 * above X Y s n
    E*E+44*E ≤ 60*upper Y s n + 45 :=
  localized_square (X:=X) (K:=above X Y s n) (by omega)

def Strip (X Y : Int) (s : State) (n : Nat) : Prop :=
  ∀ i, i<n → Y≤(run s i).pos.2 → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4

theorem Strip.clear (hb : Strip X Y s n) : above X Y s n=0 := by
  unfold above
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h₀ : Y≤s.pos.2 → inside X s.pos.1 := hb 0 (by omega)
    have ht : Strip X Y (step s) n := by
      intro i hi
      have := hb (1+i) (by omega)
      rw [run_add] at this
      exact this
    rw [debit,ih ht]
    split
    · rename_i h
      exact False.elim (h.2 (h₀ (of_decide_eq_true h.1)))
    · rfl

theorem Strip.square (hb : Strip X Y s n) :
    crossings Y s n * crossings Y s n + 44 * crossings Y s n ≤ 60 * upper Y s n + 45 := by
  have := square_with_gaps X Y s n
  simpa only [hb.clear,Nat.mul_zero,Nat.sub_zero] using this

theorem Strip.sparse (hb : Strip X Y s n) (k : Nat)
    (hk : 60*(k*k)+16*k+1 ≤ upper Y s n) : k * crossings Y s n ≤ upper Y s n := by
  have h := averaged (m:=5*k) (X:=X) (Y:=Y) (s:=s) (n:=n) (K:=0)
    (by rw [hb.clear]; omega)
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm k 5 k,Nat.mul_zero] at h
  omega

end
end LangtonsAnt.Mouth
