import PowerCurrent

/-!
# Large occupation builds a strict north-east ladder

An entire run of long moves is charged to the loss of a single monotone
potential. It is not charged afresh at each transverse advance.
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def depth (s : State) (n L : Nat) (p : Point) :=
  (weight s.pos + (rangeSize s n : Int) - weight p).toNat / L

variable {s : State} {n L C W : Nat} {p q : Point}

theorem depth_le (hv : 0 < visits s n p) (L : Nat) :
    depth s n L p ≤ 2*rangeSize s n / L := by
  have := (extent (mem_sites hv)).1
  exact Nat.div_le_div_right (by omega)

theorem depth_mono (h : Forward p q) : depth s n L q ≤ depth s n L p := by
  unfold Forward at h
  unfold depth weight
  exact Nat.div_le_div_right (by omega)

theorem depth_step (hL : 0 < L) (hv : 0 < visits s n q)
    (hw : weight q = weight p + L) : depth s n L p = depth s n L q + 1 := by
  have := (extent (mem_sites hv)).2
  unfold depth
  rw [← Nat.add_div_right _ hL]
  congr 1
  omega

private theorem follow (vertical : Bool) (hL : 0 < L) (hc : 64*L ≤ C)
    (h : C*(16*L)*4^depth s n L p < visits s n p) :
    ∃ q, Rise vertical p q ∧ C*4^depth s n L q < visits s n q := by
  suffices aux : ∀ k p, depth s n L p ≤ k → C*(16*L)*4^depth s n L p < visits s n p →
      ∃ q, Rise vertical p q ∧ C*4^depth s n L q < visits s n q from
    aux _ p (Nat.le_refl _) h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hk hp
    have hot : 64*L < visits s n p := Nat.lt_of_le_of_lt
      (Nat.le_trans hc (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<16*L))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))) hp
    rcases jump vertical p hL hot with ⟨q,hf,hw,hv⟩ | ⟨q,hr,hv⟩
    · have hq : 0 < visits s n q := by omega
      have hd := depth_step hL hq hw
      have ht := Nat.lt_of_lt_of_le hp hv
      rw [hd,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 4] at ht
      obtain ⟨r,hr,hu⟩ := ih (depth s n L q) (by omega) q (Nat.le_refl _)
        (Nat.lt_of_mul_lt_mul_left ht)
      refine ⟨r,?_,hu⟩
      unfold Rise Forward at hr ⊢
      unfold Forward at hf
      cases vertical <;> simp at hr ⊢ <;> omega
    · have hd : depth s n L q ≤ depth s n L p := depth_mono hr.1
      have ht := Nat.lt_of_lt_of_le hp hv
      rw [Nat.mul_comm C (16*L),Nat.mul_assoc] at ht
      exact ⟨q,hr,Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) hd))
        (Nat.lt_of_mul_lt_mul_left ht)⟩

theorem advance (hL : 0 < L) (hc : 64*L ≤ C)
    (h : C*(16*L)*(16*L)*4^depth s n L p < visits s n p) :
    ∃ q, p.1 < q.1 ∧ p.2 < q.2 ∧ C*4^depth s n L q < visits s n q := by
  have hc' := Nat.le_trans hc (Nat.le_mul_of_pos_right C (by omega : 0<16*L))
  obtain ⟨r,hr,ht⟩ := follow true hL hc' h
  obtain ⟨q,hq,hu⟩ := follow false hL hc ht
  simp only [Rise,Forward,Bool.false_eq_true,ite_true,ite_false] at hr hq
  exact ⟨q,by omega,by omega,hu⟩

def base (L W : Nat) := 64*L + 8*3^W

theorem ladder_of_visits (hL : 0 < L) (k : Nat)
    (h : base L W*(16*L)^(2*k)*4^depth s n L p < visits s n p) :
    Rich (sites s n) W p k := by
  induction k generalizing p with
  | zero =>
    apply Rich.single
    apply offshoot_of_visits
    have hb : 8*3^W ≤ base L W := Nat.le_add_left _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))) h
  | succ k ih =>
    have hb : 8*3^W ≤ base L W := Nat.le_add_left _ _
    have ho : Offshoot (sites s n) p W := offshoot_of_visits (Nat.lt_of_le_of_lt
      (Nat.le_trans hb (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))) h)
    have hc : 64*L ≤ base L W*(16*L)^(2*k) := Nat.le_trans
      (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    rw [Nat.mul_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc (base L W),
      ← Nat.mul_assoc (base L W)] at h
    obtain ⟨q,hx,hy,hq⟩ := advance hL hc h
    exact (ih hq).cons ho hx hy

end
end LangtonsAnt.RangePower
