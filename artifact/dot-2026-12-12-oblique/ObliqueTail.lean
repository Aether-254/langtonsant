import ObliquePump

/-! Effective, opposite-sign translating tails from bounded northeast
diameter. No hypothesis of finite initial support is needed for the
period bound on a trajectory already known to translate. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip

variable {s : State} {r W t P : Nat} {m n : Int}

def Opposite (m n : Int) := (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n)

theorem blocks_pos (h : HighwayFrom s t P (m,n)) (k : Nat) :
    (run s (t+P*k)).pos = ((run s t).pos.1 + (k:Int)*m, (run s t).pos.2 + (k:Int)*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (h _ (by omega)).1, ih, Int.natCast_succ,
      Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    simp only [Int.add_assoc]

theorem Cone.drift_sign (h : Cone s r W) (hh : HighwayFrom s t P (m,n))
    (hm : 0 < m) : n < 0 := by
  apply Classical.byContradiction
  intro hn
  let k := W+1
  have hx : (W : Int) < (k:Int)*m := by
    have he := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.natCast_nonneg k)
    rw [Int.mul_one] at he
    unfold k at *
    omega
  have hy : 0 ≤ (k:Int)*n := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have he : NE (run s t).pos (run s (t+P*k)).pos := by
    rw [blocks_pos hh]
    unfold NE
    dsimp
    omega
  have hl := h _ _ (seen_at _ _) (seen_at _ _) he
  rw [blocks_pos hh] at hl
  simp only [cost, Int.mul_add] at hl
  have hz := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (r:Int)+1 by omega)
    (show 0 ≤ (k:Int)*m by omega)
  rw [Int.one_mul] at hz
  omega

theorem Cone.period_pos (h : Cone s r W) (hh : HighwayFrom s t P (m,n))
    (hm : 0 < m) : P ≤ m.natAbs * columnCap r W := by
  have hx (i : Nat) (hi : t ≤ i) :
      (run s (i+P)).pos.1 = (run s i).pos.1 + m := congrArg Prod.fst (hh i hi).1
  have he := period_le_of_column_visits hm h.columns hx
  rw [show m.toNat = m.natAbs by omega] at he
  exact he

theorem Cone.period (h : Cone s r W) (hh : HighwayFrom s t P (m,n))
    (hm : m ≠ 0) : Opposite m n ∧ P ≤ m.natAbs * columnCap r W := by
  by_cases hp : 0 < m
  · exact ⟨.inl ⟨hp,h.drift_sign hh hp⟩, h.period_pos hh hp⟩
  · have hh' : HighwayFrom (rotateState .south s) t P (-m,-n) := hh.rotate .south
    have hn := h.half_turn.drift_sign hh' (by omega)
    have he := h.half_turn.period_pos hh' (by omega)
    rw [Int.natAbs_neg] at he
    exact ⟨.inr ⟨by omega,by omega⟩, he⟩

def BoundedTail (s : State) (r W : Nat) : Prop :=
  ∃ t P : Nat, ∃ m n : Int, 0 < P ∧ Opposite m n ∧ m.natAbs ≤ driftCap r W ∧
    P ≤ m.natAbs * columnCap r W ∧ HighwayFrom s t P (m,n) ∧ readCycle s t P

theorem Cone.effective (h : Cone s r W) (hf : FiniteSupport s.board) : BoundedTail s r W := by
  rcases h.escapes with he | hw
  · obtain ⟨t,P,m,n,hP,hm,hd,hh,hr⟩ := h.pump hf he
    obtain ⟨hs,hc⟩ := h.period hh (by omega)
    exact ⟨t,P,m,n,hP,hs,hd,hc,hh,hr⟩
  · have he : EscapesEast (rotateState .south s) := by
      intro x
      obtain ⟨N,hN⟩ := hw (-x)
      refine ⟨N,fun i hi => ?_⟩
      rw [rotate_run]
      change x < -(run s i).pos.1
      have := hN i hi
      omega
    obtain ⟨t,P,m,n,hP,hm,hd,hh,hr⟩ := h.half_turn.pump (finiteSupport_rotate hf .south) he
    have hh' : HighwayFrom s t P (-m,-n) := by
      have ha := hh.rotate .south
      rw [rotate_south_twice] at ha
      exact ha
    obtain ⟨hs,hc⟩ := h.period hh' (by omega)
    refine ⟨t,P,-m,-n,hP,hs,by rw [Int.natAbs_neg]; exact hd,hc,hh',?_⟩
    intro j
    simpa only [rotate_readColor] using hr j

theorem BoundedTail.of_suffix {T : Nat} (h : BoundedTail (run s T) r W) : BoundedTail s r W := by
  obtain ⟨t,P,m,n,hP,hs,hd,hc,hh,hr⟩ := h
  refine ⟨T+t,P,m,n,hP,hs,hd,hc,?_,?_⟩
  · intro i hi
    have he := hh (i-T) (by omega)
    rw [← run_add, ← run_add, show T+(i-T+P)=i+P by omega, show T+(i-T)=i by omega] at he
    exact he
  · intro j
    have he := hr j
    unfold readColor at he ⊢
    rw [← run_add, ← run_add, show T+(t+j+P)=T+t+j+P by omega, show T+(t+j)=T+t+j by omega] at he
    exact he

theorem effective_tail {T : Nat} (h : Cone (run s T) r W) (hf : FiniteSupport s.board) :
    BoundedTail s r W := (h.effective (finiteSupport_run s hf T)).of_suffix

end LangtonsAnt.Oblique
