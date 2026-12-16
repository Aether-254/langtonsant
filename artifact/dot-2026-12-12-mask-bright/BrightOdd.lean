import BrightHalf

/-!
# For odd masks, the opposite half-stride supplies disjoint extra pairs
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

variable {m : List Bool}

theorem half_mark (hm : true∈m) (ho : m.length%2≠0) :
    mark m (half m.length)=true := by
  rw [mark,half,ite_eq_right ho]
  exact (cyclic m _).trans (anchor_data hm).2.1

theorem odd_count (hm : true∈m) (ho : m.length%2≠0) (hq : 3≤m.length) :
    2*(gaps (half m.length) (fee m)-1)≤saving m := by
  apply interior_count (half_mark hm ho) <;> rw [half,ite_eq_right ho] <;> omega

theorem odd_gain (hm : true∈m) (he : admissible m 0) (hv : admissible m 1)
    (ho : m.length%2≠0) :
    let D := gaps (half m.length) (fee m)
    2*(D-1)≤saving m ∧ 18≤saving m ∧ 5*D-3≤deleted m ∧ 47≤deleted m := by
  have hd := (guarded hm he hv).1
  have hq : 3≤m.length := by
    have hf := amount_pos hm
    have hs := (split_fees m).1
    have ha := he.1
    have hb := hv.1
    rw [half,ite_eq_right ho] at ha hb
    omega
  have hx := odd_count hm ho hq
  dsimp only [deleted]
  omega

theorem odd_price (hm : true∈m) (he : admissible m 0) (hv : admissible m 1)
    (ho : m.length%2≠0) :
    book.card m*2^18≤Causal.book.card m ∧
    book.card m*2^47≤limit (half m.length) (fee m) := by
  obtain ⟨_,hs,_,hd⟩ := odd_gain hm he hv ho
  rw [←factor,←exact_factor]
  exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)⟩

theorem odd_improves (h : Occurs m) (ho : m.length%2≠0) :
    book.bound m<Causal.book.bound m ∧ book.ceiling m<Causal.book.ceiling m :=
  earlier h.1 (Nat.lt_of_lt_of_le (by decide : 0<18)
    (odd_gain h.mark (price h 0) (price h 1) ho).2.1)

theorem odd_ink {l : List Bool} {r k : Nat} (h : (r,k)∈book.scan l)
    (ho : (shrink l).length%2≠0) :
    let m := shrink l
    let p := half m.length
    let a := fee m
    let D := gaps p a
    (seed p a r).black.length+(4*D-2)≤window p a := by
  rw [book.scan_eq] at h
  obtain ⟨hm,he,hv,_,_⟩ := pool_iff.mp (Book.stock_iff.mp h).1
  have hs := (odd_gain hm he hv ho).1
  have hi := scan_ink (l:=l) (r:=r) (k:=k) (by rw [book.scan_eq];exact h)
  have hl := exact_length (half (shrink l).length) (fee (shrink l))
  rw [positions_size] at hl
  dsimp only at hi ⊢
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.half_mark
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.odd_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.odd_gain
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.odd_price
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.odd_improves
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.odd_ink
