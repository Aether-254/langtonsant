import RecordWire

/-!
# A finite dictionary containing every length-n enclosure record word

There is no pre-witness condition and the catalogue is independent of
the seed, rectangle, and start. L chooses the adaptive lag scale, D
is the density reciprocal it supports, q controls the sparse code.
-/
namespace LangtonsAnt.FinitePassage.Span
open Signal

def unionCost (L D q n : Nat) : Nat :=
  (n+L)/(2^q)+(q+1)*(2*n/D+4*L)

variable {s : State} {a b c d : Int} {L D q n k : Nat}

theorem all_words (h : InkRectangle s a b c d) (hL : 0<L)
    (hd : 0<D) (hD : 2*D≤recordCharge L) (T n q : Nat) :
    factor s a b c d T n∈dictionary L q n (unionCost L D q n) := by
  obtain ⟨P,hp⟩ := scale_lag s hL
  have ht := hp.change_bound (Nat.dvd_refl P) h hD T n
  have he : P+count (change (record s a b c d) P) T n ≤ 2*n/D+4*L := by
    rw [←Nat.add_mul_div_left _ _ hd,Nat.le_div_iff_mul_le hd,Nat.mul_comm,
      Nat.mul_add D P]
    rw [Nat.mul_add D P,Nat.mul_left_comm D 2] at ht
    have hl := Nat.mul_le_mul_left D hp.le
    rw [Nat.mul_left_comm D 4]
    omega
  apply dictionary_has (f:=record s a b c d) hp.pos hp.le
  exact Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add_left hp.le _))
    (Nat.mul_le_mul_left _ he)

/-- A finite envelope for the number of different words across
*all* records of all seeds, arbitrary valid boxes, and all starts. -/
theorem union_bound (hL : 0<L) (hd : 0<D) (hD : 2*D≤recordCharge L) (n q : Nat) :
    ∃ ws : List (List Bool), ws.length=L*2^(unionCost L D q n) ∧
      ∀ (s : State) (a b c d : Int) (T : Nat), InkRectangle s a b c d →
        factor s a b c d T n∈ws :=
  ⟨dictionary L q n (unionCost L D q n),dictionary_length _ _ _ _,
    fun _ _ _ _ _ T h => all_words h hL hd hD T n q⟩

theorem union_budget (hk : 0<k) (hskip : 4*k≤2^q)
    (hn : 16*k*(q+1)*L≤n) :
    L+unionCost L (8*k*(q+1)) q n ≤ n/k := by
  have h₁ := Nat.le_trans (Nat.mul_le_mul_right ((n+L)/(2^q)) hskip)
    (Nat.mul_div_le (n+L) (2^q))
  have h₂ := Nat.mul_div_le (2*n) (8*k*(q+1))
  have h₃ := Nat.le_mul_of_pos_left L hk
  have h₄ := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left L (show 0<q+1 by omega))
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₂ hn
  rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm,Nat.mul_add,unionCost,Nat.mul_add,
    Nat.mul_add (q+1),Nat.mul_add k ((q+1)*_),Nat.mul_left_comm (q+1) 4,
    Nat.mul_left_comm k 4]
  omega

theorem union_size (hk : 0<k) (hskip : 4*k≤2^q)
    (hn : 16*k*(q+1)*L≤n) :
    L*2^(unionCost L (8*k*(q+1)) q n) ≤ 2^(n/k) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n:=L))))
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (union_budget hk hskip hn)

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.all_words
#print axioms LangtonsAnt.FinitePassage.Span.union_bound
#print axioms LangtonsAnt.FinitePassage.Span.union_size
