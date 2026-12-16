import BookPanel

/-!
# Weighted period budgets, cutoffs and parity for a covering family
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

variable (b : Book) {l : List Bool} {ps : List Nat} {P k r : Nat}

theorem frequency (hp : OccursWith l P) :
    P≤(shrink l).length*((b.periods l).count P) :=
  charge_list (fun _ h => b.words_iff.mpr h) hp

theorem budget (hd : ps.Nodup) (h : ∀ P∈ps, OccursWith l P) :
    ps.sum≤(shrink l).length*b.card (shrink l) :=
  Nat.le_trans (slots (fun _ he => b.words_iff.mpr he) hd h)
    (Nat.mul_le_mul_left _ (b.word_count l))

theorem total (l : List Bool) :
    (roots l).sum≤(shrink l).length*b.card (shrink l) :=
  b.budget (dedup_distinct (roster l)) (fun _ h => roots_iff.mp h)

theorem triangular (hl : 0<l.length) :
    let m := shrink l
    let t := (roots l).length
    t*(t+1)≤if m.length%2=0 then 2*b.card m else b.card m :=
  tighten hl (b.total l)

theorem cost (hp : OccursWith l P) : P≤(shrink l).length*b.card (shrink l) := by
  simpa using b.budget (ps:=[P]) (by simp) (by simpa using hp)

def ceiling (m : List Bool) := if m.length%2=0 then b.card m else b.card m/2

theorem le_limit (m : List Bool) : b.ceiling m≤limit (half m.length) (fee m) := by
  apply Nat.le_trans _ (b.bounded m)
  unfold ceiling
  split <;> omega

theorem all_hits (h : (r,k)∈pool (shrink l)) : k≤b.ceiling (shrink l) := by
  let m := shrink l
  have hq : 0<m.length := (pool_sound h).1
  have hh : OccursWith l (tick (half m.length) k) :=
    roster_iff.mp (List.mem_map.mpr ⟨(r,k),h,rfl⟩)
  have he : 2*half m.length*k≤m.length*b.card m := b.cost hh
  change k≤b.ceiling m
  unfold ceiling
  split
  · next ho =>
    rw [show 2*half m.length=m.length by rw [half,ite_eq_left ho];omega] at he
    exact Nat.le_of_mul_le_mul_left he hq
  next ho =>
    rw [half,ite_eq_right ho,Nat.mul_comm 2 m.length,Nat.mul_assoc] at he
    have := Nat.le_of_mul_le_mul_left he hq
    omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.frequency
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.budget
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.total
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.triangular
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.cost
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.le_limit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.all_hits
