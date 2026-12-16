import EdgeCone

namespace LangtonsAnt.Oblique.Flow.Roof
open DiagonalStrip

variable {p q o : Point} {n x y b k K fuel : Nat} {C : Credit} {s : State} {a : Board}

theorem rel_move (o p : Point) (d : Direction) :
    rel o (move p d) = move (rel o p) d := by
  cases d <;> simp [rel,move,Prod.ext_iff] <;> omega

private theorem idx_lt (hp : inside n p)
    (hlt : weight p < weight q) : idx p < idx q := by
  let i := (weight p).toNat
  let j := (weight q).toNat
  have hi : p.1.toNat ≤ i := by unfold i;unfold inside weight at *;omega
  have h : i+1 ≤ j := by unfold i j;unfold inside weight at *;omega
  have hm := Nat.mul_le_mul h (Nat.succ_le_succ h)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ i (i+1)] at hm
  change i*(i+1)+i+(i+1+1) ≤ j*(j+1) at hm
  change i*(i+1)/2+p.1.toNat < j*(j+1)/2+q.1.toNat
  omega

theorem idx_inj (hp : inside n (rel o p)) (hq : inside n (rel o q))
    (he : idx (rel o p) = idx (rel o q)) : p=q := by
  have hw : weight (rel o p) = weight (rel o q) := by
    rcases Int.lt_trichotomy (weight (rel o p)) (weight (rel o q)) with h|h|h
    · have := idx_lt hp h;omega
    · exact h
    · have := idx_lt hq h;omega
  unfold idx at he
  rw [hw] at he
  have h := Nat.add_left_cancel he
  simp only [inside,rel,weight] at hp hq hw h
  apply Prod.ext <;> omega

def Agree (n : Nat) (o : Point) (a : Board) (b : Nat) :=
  ∀ p, inside n (rel o p) → a p=b.testBit (idx (rel o p))

theorem Agree.flip_in (ha : Agree n o a b) (hp : inside n (rel o p)) :
    Agree n o (flip a p) (b ^^^ 2^idx (rel o p)) := by
  intro q hq
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ha q hq]
  by_cases ht : q=p
  · subst q;simp
  have hne : idx (rel o p) ≠ idx (rel o q) := fun h => ht (idx_inj hp hq h).symm
  simp [flip_other _ ht,hne]

theorem Agree.flip_out (ha : Agree n o a b) (hp : ¬inside n (rel o p)) :
    Agree n o (flip a p) b := by
  intro q hq
  rw [flip_other _ (show q ≠ p from fun he => hp (he ▸ hq)),ha q hq]

theorem Safe.cap (hs : Safe n K fuel C) (b : Nat) :
    balance C b true ≤ K+1 ∧ balance C b false ≤ K+1 := by
  by_cases h : C b=0
  · simp [balance,h]
  have := hs.closed b
  simp only [test,h,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at this
  exact this.1

theorem scan_le {x' y' : Nat} {d : Direction}
    (h : scan n C k b p d x' y'=true) (hx : x ≤ x') (hy : y ≤ y') :
    scan n C k b p d x y=true := by
  induction k generalizing b p d x x' y y' with
  | zero => contradiction
  | succ k ih =>
    rw [scan] at h ⊢
    split at h <;> rename_i ha
    · rw [ite_eq_left ha]
    rw [ite_eq_right ha]
    split at h <;> rename_i hi
    · rw [ite_eq_left hi]
      exact ih h (Nat.add_le_add_right hx _) (Nat.add_le_add_right hy _)
    rw [ite_eq_right hi]
    have := of_decide_eq_true h
    exact decide_eq_true (by omega)

theorem scan_out (h : scan n C k b (rel o s.pos) s.dir x y=true)
    (hu : ¬above n (rel o s.pos)) (hp : ¬inside n (rel o s.pos)) :
    x ≤ balance C b true ∧ y ≤ balance C b false := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [scan,ite_eq_right hu,ite_eq_right hp] at h
    exact of_decide_eq_true h

theorem scan_in (h : scan n C (k+1) b (rel o s.pos) s.dir x y=true)
    (ha : Agree n o s.board b) (hp : inside n (rel o s.pos)) :
    scan n C k (b ^^^ 2^idx (rel o s.pos)) (rel o (step s).pos) (step s).dir
      (x+fee true o s) (y+fee false o s)=true := by
  have hu : ¬above n (rel o s.pos) := by unfold inside at hp;unfold above;omega
  rw [scan,ite_eq_right hu,ite_eq_left hp] at h
  simp only [fee,step,rel_move,ha s.pos hp]
  exact h

#print axioms idx_inj
#print axioms scan_in
end LangtonsAnt.Oblique.Flow.Roof
