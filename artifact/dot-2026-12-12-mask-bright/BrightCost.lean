import BrightBook

/-!
# Exact index-space savings and an unchanged deadline interface
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

def deleted (m : List Bool) :=
  let D := gaps (half m.length) (fee m)
  2*D+(D-1)+saving m

theorem full_count (m : List Bool) :
    exponent m+deleted m=panelSize m := by
  let p := half m.length
  let a := fee m
  have he := length_eq m
  have hc := Causal.lengths p a
  rw [Causal.visible_size] at hc
  have hw := exact_length p a
  rw [positions_size] at hw
  change exponent m+saving m=Causal.bits p a at he
  change exponent m+(2*gaps p a+(gaps p a-1)+saving m)=window p a
  omega

theorem exact_factor (m : List Bool) :
    book.card m*2^deleted m=limit (half m.length) (fee m) := by
  change 2^exponent m*2^deleted m=2^panelSize m
  rw [←Nat.pow_add,full_count]

theorem count_weak (m : List Bool) : book.card m≤Causal.book.card m := no_more _

theorem never_later (m : List Bool) :
    book.bound m≤Causal.book.bound m ∧ book.ceiling m≤Causal.book.ceiling m := by
  have h := count_weak m
  refine ⟨Nat.mul_le_mul_left _ (Nat.add_le_add_left h _),?_⟩
  unfold Book.ceiling
  split <;> omega

theorem earlier {m : List Bool} (hq : 0<m.length) (hs : 0<saving m) :
    book.bound m<Causal.book.bound m ∧ book.ceiling m<Causal.book.ceiling m := by
  have hc : 0<book.card m := Nat.pow_pos (by decide)
  have hm : book.card m*2≤Causal.book.card m := by
    rw [←factor]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hs)
  have hh := half_pos hq
  refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (by omega) _) (by omega),?_⟩
  unfold Book.ceiling
  split <;> omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.full_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.exact_factor
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.count_weak
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.never_later
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.earlier
