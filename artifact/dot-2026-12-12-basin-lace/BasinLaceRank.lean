import BasinLaceShift

/-!
# The charge schedule at depths 1, 3, 5, 7 and 12

A whole-block average can replace the current marginal charge
because the remaining charges are nonincreasing as one advances.
The block has at most eight columns and never overshoots the endpoint.
-/
namespace LangtonsAnt.Basin.Lace
open Oct Tier

variable {s : State} {N d : Nat} {X : Int}
  {f : Int → Nat} {g : Int → Nat → Nat}

theorem fee_le (d : Nat) : fee d≤8 := by
  unfold fee
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem fee_advance (k d : Nat) : work d ≤ fee d*k+work (d-k) := by
  unfold fee work
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem Checked.charges (a : Checked) (o : Oct.Checked) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+(d:Int)≤(run s N).pos.1) (hd : 0<d) :
    Repay (charged f g) X (min 8 d) (fee d) := by
  have hi := h X (Int.le_refl _)
  have hb := fee_le d
  by_cases h3 : 3≤d
  · have hq := hi.three hs (by omega)
    by_cases h5 : 5≤d
    · by_cases hb5 : Spot s N X 5
      · have := hi.black 5 hb5
        have := hi.black 7 (hb5.mono (Nat.le_refl _) (by decide))
        have := hi.black 12 (hb5.mono (Nat.le_refl _) (by decide))
        exact single (by omega) (by unfold charged;omega)
      by_cases h7 : 7≤d
      · by_cases hb7 : Spot s N X 7
        · exact (pay_seven a.first h hs (by omega) hb5 hb7).mono (by omega) hb
        by_cases h12 : 12≤d
        · by_cases hb12 : Spot s N X 12
          · exact (pay_twelve a.second h hs (by omega) hb7 hb12).mono (by omega) hb
          · exact (pay_clean (last o) h hs (by omega) hb12).mono (by omega) hb
        · apply (pay_clean a.second h hs (by omega) hb7).mono (by omega)
          simp [fee,h12,h7]
      · apply (pay_clean a.first h hs (by omega) hb5).mono (by omega)
        simp [fee,show ¬12≤d by omega,h7,h5]
    · apply single (by omega)
      simp only [fee,ite_eq_right (show ¬12≤d by omega),
        ite_eq_right (show ¬7≤d by omega),ite_eq_right h5,ite_eq_left h3]
      unfold charged;omega
  · have := hi.one hs (by omega)
    apply single (by omega)
    simp only [fee,ite_eq_right (show ¬12≤d by omega),ite_eq_right (show ¬7≤d by omega),
      ite_eq_right (show ¬5≤d by omega),ite_eq_right h3]
    unfold charged;omega

theorem Checked.deep (a : Checked) (o : Oct.Checked) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+12≤(run s N).pos.1) : Pays (charged f g) X :=
  a.charges o h hs (d:=12) (by omega) (by decide)

theorem Checked.settle (a : Checked) (o : Oct.Checked)
    (h : Offers s N X f g) (hs : s.pos.1<X) (he : X+(d:Int)≤(run s N).pos.1) :
    work d≤cash (charged f g) X d := by
  apply greedy _ _ _ _ rfl
  intro x n hx hxy hn
  have hx' : Offers s N x f g := fun y hy => h y (by omega)
  obtain ⟨k,hk,hu,ha⟩ := a.charges o hx' (by omega) (d:=n) (by omega) hn
  have := fee_advance k n
  exact ⟨k,hk,by omega,by omega⟩

end LangtonsAnt.Basin.Lace
