import DuoRange

/-!
# Prefix credit and the simultaneous two-target profile

The running grade is a lower bound for 244530 times the reciprocal
of a sustainable prefix frequency. Short lines through attained
corners are checked at the same time as the final 5/24 line.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def grade (j : Nat) : Nat :=
  if j≤12 then
    if j≤6 then
      if j≤1 then 0 else if j≤2 then 244530 else 489060
    else if j≤10 then (if j≤7 then 529815 else 652080)
    else if j≤11 then 782496 else 800280
  else if j≤17 then
    if j≤13 then 869440 else if j≤15 then 902880 else 978120
  else if j≤24 then (if j≤20 then 1053360 else 1075932)
  else if j≤27 then 1132560 else 1155960

def update (T V r : Nat) := max r (244530*T/V)

def Ledger (q : Point) (c L T V n : Nat) (s : State) : Prop :=
  ∀ k≤n, c*(T+k) ≤ L*(V+inside [O,q] s k)

def Shape (T V K : Nat) : Prop :=
  (105<K ∨ 2*V≤T+1 ∧ 3*V≤T+4 ∧ 4*V≤T+13) ∧
  (60<K ∨ 3*V≤T+2 ∧ 4*V≤T+4)

def shaped (T V K : Nat) :=
  if 105<K then true else
    decide (2*V≤T+1 ∧ 3*V≤T+4 ∧ 4*V≤T+13) &&
      (decide (60<K) || decide (3*V≤T+2 ∧ 4*V≤T+4))

def Bounds (c L T V K : Nat) : Prop :=
  V≤30 ∧ 2*V≤T+2 ∧ 3*V≤T+8 ∧ 14*V≤3*T+74 ∧ 24*V≤5*T+K ∧ Shape T V K ∧ c*grade V≤L*244530

def short (T V : Nat) : Bool :=
  if V≤6 then decide (2*V≤T+2) else if V≤10 then decide (3*V≤T+8)
  else if V≤16 then decide (14*V≤3*T+74) else true

def pass (T V K r : Nat) :=
  decide (V≤30) && decide (24*V≤5*T+K) && short T V && shaped T V K && decide (grade V≤r)

variable {q : Point} {s : State} {c L T V K r n : Nat}

theorem positive (hd : 5*L<24*c) (ht : 0<T) (h : c*T≤L*V) : 5*T<24*V := by
  have hu := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd ht)
    (show 24*c*T ≤ 24*(L*V) by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 24 h)
  rw [show 5*L*T=L*(5*T) by ac_rfl,show 24*(L*V)=L*(24*V) by ac_rfl] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem Ledger.next (h : Ledger q c L T V (n+1) s) :
    Ledger q c L (T+1) (V+touch q s.pos) n (step s) := by
  intro k hk
  have := h (k+1) (by omega)
  rwa [count_step,←Nat.add_assoc,show T+k+1=T+1+k by omega,←Nat.add_assoc] at this

theorem Ledger.grow (h : Ledger q c L T V n s) (hr : c*r≤L*244530) :
    c*update T V r ≤ L*244530 := by
  have ha : c*T≤L*V := h 0 (Nat.zero_le _)
  unfold update
  rcases Nat.le_total (244530*T/V) r with he|he
  · rwa [Nat.max_eq_left he]
  rw [Nat.max_eq_right he]
  by_cases hv : V=0
  · simp [hv]
  apply Nat.le_of_mul_le_mul_right _ (show 0<V by omega)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.div_mul_le_self _ _))
    (by rw [show c*(244530*T)=244530*(c*T) by ac_rfl,
            show L*244530*V=244530*(L*V) by ac_rfl]
        exact Nat.mul_le_mul_left _ ha)

theorem shaped_ok (h : shaped T V K=true) : Shape T V K := by
  unfold shaped at h
  split at h
  · unfold Shape;omega
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    exact ⟨Or.inr h.1,h.2⟩

theorem pass_bounds (h : pass T V K r=true) (hk : K≤134) (hr : c*r≤L*244530) :
    Bounds c L T V K := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1,?_,?_,?_,h.1.1.1.2,shaped_ok h.1.2,Nat.le_trans (Nat.mul_le_mul_left c h.2) hr⟩
  all_goals
    have hs := h.1.1.2
    unfold short at hs
    repeat' first | omega | rw [decide_eq_true_eq] at hs | split at hs

theorem Bounds.weaken (h : Bounds c L T V K) {T' K' : Nat} (ht : T≤T') (hk : K≤K') :
    Bounds c L T' V K' := by
  unfold Bounds Shape at *
  omega

end LangtonsAnt.RangePower.Root.Duo
