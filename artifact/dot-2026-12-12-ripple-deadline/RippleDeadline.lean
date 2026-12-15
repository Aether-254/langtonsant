import RippleStop
import BandEscape

/-!
# An explicit upper bound for the key decision time

Two different keys that explain N = n+2 common bits, with respective
support budgets m and q, must together pay for every distinct site in
the n-query interior. Hence n ≤ horizon (m+q). This is a sufficient
worst-case bound, not an assertion of attainment.
-/
namespace LangtonsAnt.Ripple
open RangePower.Root.Cone.Bands (horizon cover_window)

variable {a b : State} {m n q : Nat}

theorem interior_cover (s : State)
    (hp : (roll (guess (signal s) (key s)) n).length ≤ m) :
    n≤horizon m ∧ 4*n.log2≤m+25 := by
  rw [right_guess] at hp
  let u := canonical (step s)
  let L := roll (readColor u) n
  let A := L ++ List.replicate (m-L.length) (0,0)
  have h : L.length≤m := hp
  have hl : A.length=m := by simp [A];omega
  have hc : ∀ i, i<n → (run u (0+i)).pos∈A := by
    intro i hi
    rw [Nat.zero_add]
    refine List.mem_append.mpr (.inl (mem_roll.mpr ⟨i,hi,?_⟩))
    exact wordPos_reads (canonical_pos _) (canonical_dir _) i
  simpa only [hl] using cover_window u 0 n A hc

theorem mixed_budget (ha : Light a m) (hb : Light b q)
    (h : Same (signal a) (signal b) (n+2)) (hk : key a≠key b) :
    n≤horizon (m+q) ∧ 4*n.log2≤m+q+25 := by
  have he : (!key a)=key b := by revert hk; cases key a <;> cases key b <;> decide
  apply interior_cover a
  rw [← split_bill (opposite_guess (signal a) (key a)),he,(h.guess_eq (key b)).bill_eq]
  exact Nat.add_le_add (bill_le ha n) (bill_le hb n)

theorem decision_bound (ha : Light a m)
    (hn : horizon (2*m)<n ∨ 2*m+25<4*n.log2) :
    identify (sample (signal a) (n+2)) m=some (key a) ∧
    predict (sample (signal a) (n+2))=key a := by
  rw [identify_sample,predict_sample,exact_stop ha]
  have ht := bill_le ha n
  have hw : m<bill (guess (signal a) (!key a)) n := by
    apply Nat.lt_of_not_le
    intro h
    have hc := interior_cover (n:=n) (m:=2*m) a (by
      rw [← split_bill (opposite_guess (signal a) (key a))]; omega)
    omega
  exact ⟨hw,cheaper (Nat.lt_of_le_of_lt ht hw)⟩

theorem budget_deadline (ha : Light a m) :
    identify (sample (signal a) (horizon (2*m)+3)) m=some (key a) :=
  (decision_bound (n:=horizon (2*m)+1) ha (.inl (Nat.lt_succ_self _))).1

end LangtonsAnt.Ripple
