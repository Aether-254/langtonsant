import BookSource

/-!
# The causal decoder as an executable decision procedure
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

def book : Book where
  card m := size (half m.length) (fee m)
  decode m z := expand (half m.length) (fee m) z
  bounded m := Nat.le_trans (smaller _ _)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  valid _ _ _ := expand_lt _ _ _
  represent := by
    intro v m T i _ _ _
    dsimp only
    intro h
    exact ⟨code _ _ _,code_lt _ _ _,copy h⟩

theorem exact_count (m : List Bool) :
    book.card m*2^(gaps (half m.length) (fee m)-1)=count m :=
  factor _ _

variable {m l w : List Bool} {r k P : Nat}

theorem strengthens (hm : true∈m) (he : admissible m 0) (ho : admissible m 1) :
    book.card m*512≤count m ∧
    book.card m*536870912≤limit (half m.length) (fee m) := by
  obtain ⟨hd,_,hu⟩ := guarded hm he ho
  have h : book.card m*512≤count m := by
    rw [←exact_count,show 512=2^9 by decide]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have := Nat.mul_le_mul_right 1048576 h
  rw [Nat.mul_assoc] at this
  exact ⟨h,Nat.le_trans this hu⟩

theorem improves (h : Occurs m) :
    book.bound m < Punch.bound m ∧ book.ceiling m < maxHit m := by
  have hp := half_pos h.1
  have hz : 0<book.card m := Nat.pow_pos (by decide)
  have hh := (strengthens h.mark (price h 0) (price h 1)).1
  refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (by omega) _) (by omega),?_⟩
  unfold Book.ceiling maxHit
  split <;> omega

theorem complete (l : List Bool) : (book.find l).isSome=true ↔ Occurs l :=
  book.find_iff l

theorem full_words : w∈book.readWords l ↔ Joint l w := book.readWords_iff
theorem full_times : P∈book.times l ↔ OccursWith l P := book.times_iff

theorem all_ink (h : (r,k)∈book.scan l) :
    let m := shrink l
    let p := half m.length
    (seed p (fee m) r).black.length≤width p (fee m) := by
  obtain ⟨z,_,rfl⟩ := (book.witness h).2.2.1
  exact ink _ _ z

theorem result (h : book.find l=some (r,k)) :
    let m := shrink l
    let p := half m.length
    let f := seed p (fee m) r
    let P := tick p k
    let w := vector f.toState 0 P
    0<k ∧ k≤book.ceiling m ∧ f.black.length≤width p (fee m) ∧
      0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (P+(2*p-anchor m-1)) l ∧
      HighwayFrom f.toState 0 P w ∧ RootWord.LeastReadPeriod P (readColor f.toState) ∧
      Minimal f.toState P := by
  have he : (r,k)∈book.scan l := (book.scan_eq _).symm ▸ book.find_mem h
  obtain ⟨hk,hh,_,hw⟩ := book.witness he
  exact ⟨hk,hh,all_ink he,hw⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.exact_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.strengthens
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.improves
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.complete
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.full_words
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.full_times
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.all_ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.result
