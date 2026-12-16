import SnowFourFifths

/-!
# An opening liability for the exact first return

I = 1 exactly if the opening bit is black, its **first**
return is in [0,N), and that return has a white bit and
the opposite outgoing direction. No return means no charge.
The checkerboard rule fixes the departure axis. We use
only the path and its bits; a board need not realize them.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
section
open Classical
variable {s : Path} {i n m : Nat}

noncomputable def liability (s : Path) (N : Nat) : Int :=
  if s.b 0=true ∧ s.OppDue N 0 then 1 else 0

noncomputable def levy (s : Path) (N : Nat) := 3*s.opening+2*s.liability N

theorem liability_range (s : Path) (N : Nat) :
    0≤s.liability N ∧ s.liability N≤1 := by
  unfold liability
  split <;> omega

theorem levy_black (s : Path) (N : Nat) (h : s.b 0=true) :
    s.levy N=2*s.liability N := by simp [levy,opening,positive,h]

theorem levy_white (s : Path) (N : Nat) (h : s.b 0=false) :
    s.levy N=3 := by simp [levy,opening,positive,liability,h]

theorem levy_range (s : Path) (N : Nat) : 0≤s.levy N ∧ s.levy N≤3 := by
  have := s.liability_range N
  cases hb : s.b 0 with
  | false => rw [s.levy_white N hb];omega
  | true => rw [s.levy_black N hb];omega

namespace Knot
variable (h : s.Knot i n)

noncomputable def debt (m : Nat) : Int :=
  if s.b (i+(n+2))=true ∧ h.remain.OppDue (i+1+m) i then 1 else 0

theorem debt_range (m : Nat) : 0≤h.debt m ∧ h.debt m≤1 := by
  unfold debt
  split <;> omega

theorem debt_pay (m : Nat) :
    h.remain.spent (i+1+m)+1+h.extra m+h.debt m≤s.spent (i+(n+2)+1+m) := by
  unfold debt
  split
  next hh => exact h.due_prior hh.1 hh.2
  next => rw [Int.add_zero];exact h.pay m

theorem writ_cover (m : Nat) :
    h.remain.writ (i+1+m) i ≤ s.writ (i+(n+2)+1+m) (i+(n+2))+h.debt m := by
  have hn := h.remain.writ_range (i+1+m) i
  have ho := s.writ_range (i+(n+2)+1+m) (i+(n+2))
  have hd := h.debt_range m
  by_cases hp : h.remain.OppDue (i+1+m) i
  · cases hb : s.b (i+(n+2)) with
    | false =>
      have hh : s.writ (i+(n+2)+1+m) (i+(n+2))=1 :=
        ite_eq_left ⟨hb,h.opp_tail (Nat.le_refl i) hp⟩
      omega
    | true =>
      have hh : h.debt m=1 := ite_eq_left ⟨hb,hp⟩
      omega
  have hh : h.remain.writ (i+1+m) i=0 := ite_eq_right (fun a => hp a.2)
  omega

theorem levy_before (m : Nat) (hi : 0<i) :
    h.remain.levy (i+1+m) ≤ s.levy (i+(n+2)+1+m) := by
  have hh : h.remain.liability (i+1+m) ≤ s.liability (i+(n+2)+1+m) := by
    have ht := s.liability_range (i+(n+2)+1+m)
    unfold liability
    rw [(h.start hi).2]
    split
    next ha => rw [ite_eq_left ⟨ha.1,h.opp_before hi ha.2⟩];omega
    next => exact ht.1
  unfold levy opening
  rw [(h.start hi).2]
  omega

theorem levy_at_white (m : Nat) (ha : s.b i=false) :
    h.remain.levy (i+1+m) ≤ s.levy (i+(n+2)+1+m) := by
  cases i with
  | zero =>
    rw [s.levy_white _ ha]
    exact (h.remain.levy_range _).2
  | succ i => exact h.levy_before m (Nat.zero_lt_succ i)

theorem levy_terminal (he : s.d i=s.d (i+(n+2))) :
    h.remain.levy (i+1+0) ≤ s.levy (i+(n+2)+1+0) := by
  cases i with
  | zero =>
    have hh : h.remain.liability (0+1+0)=0 := by
      unfold liability
      apply ite_eq_right
      rintro ⟨_,t,ht,ht',_⟩
      omega
    have := s.liability_range (0+(n+2)+1+0)
    unfold levy
    rw [h.unchanged he,hh]
    omega
  | succ i => exact h.levy_before 0 (Nat.zero_lt_succ i)

theorem levy_transition (m : Nat) (hi : i=0) (ha : h.remain.b i=true)
    (hb : s.b (i+(n+2))=true) : h.remain.levy (i+1+m)=2*h.debt m := by
  subst i
  rw [h.remain.levy_black _ ha]
  simp only [liability,debt,ha,hb]

include h in
theorem liability_old (m : Nat) (hi : i=0) (he : s.d i≠s.d (i+(n+2)))
    (ha : s.b i=true) (hb : s.b (i+(n+2))=false) :
    s.levy (i+(n+2)+1+m)=2 := by
  subst i
  have hh : s.liability (0+(n+2)+1+m)=1 := ite_eq_left ⟨ha,h.opp_join m hb he⟩
  rw [s.levy_black _ ha,hh] <;> rfl

end Knot
end
#print axioms levy_range
#print axioms Knot.debt_pay
#print axioms Knot.writ_cover
#print axioms Knot.levy_before
#print axioms Knot.levy_at_white
#print axioms Knot.levy_terminal
#print axioms Knot.levy_transition
#print axioms Knot.liability_old
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# Budgeting the two seams of an arbitrary cut

The compensating repeat is proved on the old path, not inferred
from physical alternation on the newly erased one. Either sign is
allowed at each seam and the terminal cut has its own budget.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}

noncomputable def energy7 (s : Path) (N : Nat) : Int :=
  2*s.turns N-5*s.spent N-7*s.cards N-4*s.twiceSum N-s.levy N

theorem energy7_le (s : Path) (N : Nat) : s.energy7 N+s.levy N≤2*s.turns N := by
  have := s.spent_nonneg N
  have := s.twiceSum_nonneg N
  have : 0≤s.cards N := total_nonneg (fun j => (s.writ_range N j).1)
  unfold energy7
  omega

namespace Knot
variable (h : s.Knot i n)

theorem equal_levy (m : Nat) (he : s.d i=s.d (i+(n+2))) :
    h.remain.levy (i+1+m) ≤ s.levy (i+(n+2)+1+m)+2 := by
  have := h.remain.liability_range (i+1+m)
  have := s.liability_range (i+(n+2)+1+m)
  unfold levy
  rw [h.unchanged he]
  omega

theorem equal_writ (m : Nat) (he : s.d i=s.d (i+(n+2)))
    (hw : s.writ (i+(n+2)+1+m) (i+(n+2))<h.remain.writ (i+1+m) i) :
    h.remain.levy (i+1+m) ≤ s.levy (i+(n+2)+1+m) := by
  cases ha : s.b i with
  | false => exact h.levy_at_white m ha
  | true =>
    have hb : h.remain.b i=true := by rw [h.join_bit,fix,swap,ite_eq_left he,ha]
    rw [missing_writ hb] at hw
    exact (Int.not_lt_of_ge (s.writ_range _ _).1 hw).elim

theorem seam7 (m : Nat) :
    8+2*h.adjustment+7*h.remain.writ (i+1+m) i+h.remain.levy (i+1+m)≤
    5+5*h.extra m+5*h.debt m+7*s.writ (i+(n+2)+1+m) i+
    7*s.writ (i+(n+2)+1+m) (i+(n+2))+4*positive (s.b (i+(n+2)))+
    s.levy (i+(n+2)+1+m)+(if m=0 then 3 else 0) := by
  have h₁ := s.writ_range (i+(n+2)+1+m) i
  have h₂ := s.writ_range (i+(n+2)+1+m) (i+(n+2))
  have hf := h.remain.writ_range (i+1+m) i
  have hd := h.debt_range m
  have hw := h.writ_cover m
  have ho := s.levy_range (i+(n+2)+1+m)
  have hc := h.remain.levy_range (i+1+m)
  have hp := positive_range (s.b (i+(n+2)))
  by_cases he : s.d i=s.d (i+(n+2))
  · have ha : h.adjustment=0 := by
      unfold adjustment fix swap
      rw [ite_eq_left he,ite_eq_left he]
      omega
    by_cases hm : m=0
    · subst m
      have hx : h.extra 0=0 := ite_eq_right (fun a => Nat.lt_irrefl 0 a.2)
      have hn : ¬h.remain.OppDue (i+1+0) i := by
        rintro ⟨t,ht,ht',_⟩
        omega
      have hz : h.remain.writ (i+1+0) i=0 := ite_eq_right (fun a => hn a.2)
      have := h.levy_terminal he
      rw [ite_eq_left rfl]
      omega
    have hx : h.extra m=1 := ite_eq_left ⟨he,by omega⟩
    rw [ite_eq_right hm]
    by_cases hr : s.writ (i+(n+2)+1+m) (i+(n+2))<h.remain.writ (i+1+m) i
    · have := h.equal_writ m he hr
      omega
    have := h.equal_levy m he
    omega
  have hx : h.extra m=0 := ite_eq_right (fun a => he a.1)
  have ha' : h.adjustment=2*weight (s.b i)+2*weight (s.b (i+(n+2))) := by
    unfold adjustment fix swap
    rw [ite_eq_right he,ite_eq_right he]
    cases s.b i <;> cases s.b (i+(n+2)) <;> decide
  have hj : h.remain.b i=(!s.b i) := by
    rw [h.join_bit]
    exact ite_eq_right he
  have : (0:Int)≤(if m=0 then 3 else 0) := by split <;> omega
  rw [ha']
  cases ha : s.b i with
  | false =>
    have hj' : h.remain.b i=true := by rw [hj,ha] <;> rfl
    have hz := missing_writ hj' (i+1+m)
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hh : s.writ (i+(n+2)+1+m) i=1 := ite_eq_left ⟨ha,h.opp_join m hb he⟩
      have := h.levy_at_white m ha
      have : weight false=1 := rfl
      have : positive false=1 := rfl
      omega
    | true =>
      have hi := h.first_only he (by rw [ha,hb];decide)
      have := h.levy_transition m hi hj' hb
      have := s.levy_white (i+(n+2)+1+m) (by rw [←hi,ha])
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      have : positive true=0 := rfl
      omega
  | true =>
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hi := h.first_only he (by rw [ha,hb];decide)
      have := h.liability_old m hi he ha hb
      have hz : h.debt m=0 := ite_eq_right (fun hu => Bool.false_ne_true (hb.symm.trans hu.1))
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      have : positive false=1 := rfl
      omega
    | true =>
      have : weight true= -1 := rfl
      have : positive true=0 := rfl
      omega

theorem energy7_step (m : Nat) :
    s.energy7 (i+(n+2)+1+m)≤h.remain.energy7 (i+1+m)+(if m=0 then 3 else 0) := by
  have := h.seams m
  have := h.closure.four
  have := h.seam7 m
  have := h.writs m
  have := h.debt_pay m
  have := h.positives m
  unfold energy7
  omega

end Knot

#print axioms energy7_le
#print axioms Knot.equal_levy
#print axioms Knot.equal_writ
#print axioms Knot.seam7
#print axioms Knot.energy7_step
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
