import AxialCurrent

/-!
# Quantitative local escape from rectangles

A bound K on visits to the north and east sides controls visits to
the southwest corner, independent of the board and of all visits on
the remaining sides. In a d by w rectangle the loss factor is at most
(4d+1)^w, polynomial in the long dimension for fixed height. Keeping
both port counts separately gives a second estimate of order 3^(d+w).
-/
namespace LangtonsAnt.AxialCurrent
open DiagonalStrip

/-- Distances d and w are numbers of steps to the two bounding sides.
The corner where those sides meet may be included for convenience. -/
structure Walls (s : State) (n : Nat) (p : Point) (d w K : Nat) : Prop where
  east : ∀ q : Point, q.1 = p.1+d → p.2 ≤ q.2 → q.2 ≤ p.2+w →
    (visitTimes s q n).length ≤ K
  north : ∀ q : Point, q.2 = p.2+w → p.1 ≤ q.1 → q.1 ≤ p.1+d →
    (visitTimes s q n).length ≤ K

variable {s : State} {n d w K : Nat} {p : Point}

theorem Walls.right (h : Walls s n p (d+1) w K) :
    Walls s n (move p .east) d w K := by
  constructor
  · intro q hx hy hh
    simp only [move] at hx hy hh
    exact h.east q (by omega) hy hh
  · intro q hy hx hh
    simp only [move] at hy hx hh
    exact h.north q hy (by omega) (by omega)

theorem Walls.above (h : Walls s n p d (w+1) K) :
    Walls s n (move p .north) d w K := by
  constructor
  · intro q hx hy hh
    simp only [move] at hx hy hh
    exact h.east q hx (by omega) (by omega)
  · intro q hy hx hh
    simp only [move] at hy hx hh
    exact h.north q (by omega) hx hh

theorem Walls.east_base (h : Walls s n p 0 w K) : (visitTimes s p n).length ≤ K :=
  h.east p (by simp) (by omega) (by omega)

theorem Walls.north_base (h : Walls s n p d 0 K) : (visitTimes s p n).length ≤ K :=
  h.north p (by simp) (by omega) (by omega)

/-- Additive row propagation. B includes a four-unit allowance for
endpoint and color parity errors. -/
theorem row_bound {B : Nat}
    (he : (visitTimes s (p.1+d,p.2) n).length ≤ K)
    (hn : ∀ x : Int, p.1 ≤ x → x < p.1+d →
      (visitTimes s (x,p.2+1) n).length + 4 ≤ B) :
    port s p .west n ≤ K+d*(2*B) ∧ port s p .east n ≤ K+d*(2*B) := by
  induction d generalizing p with
  | zero =>
    simp at he
    change (visitTimes s p n).length ≤ K at he
    have := (port_axes s p n).1
    simp only [Nat.zero_mul,Nat.add_zero]
    omega
  | succ d ih =>
    have hp : ((move p .east).1+d,(move p .east).2) = (p.1+↑(d+1),p.2) := by
      apply Prod.ext
      · simp only [move]; omega
      · rfl
    have h₁ := (ih (p := move p .east) (by rwa [hp]) (by
      intro x hx hh
      simp only [move] at hx hh ⊢
      exact hn x (by omega) (by omega))).1
    have h₂ := hn p.1 (by omega) (by omega)
    change (visitTimes s (move p .north) n).length + 4 ≤ B at h₂
    have h₃ := port_adjacent s p .east n
    simp only [opp] at h₃
    have := row_step s p n
    rw [Nat.succ_mul]
    omega

/-- Polynomial propagation from the two sides. D may overestimate the
distance to the right side, to allow a common bound for several cells. -/
theorem Walls.polynomial {D : Nat} (h : Walls s n p d w K) (hd : d ≤ D) :
    (visitTimes s p n).length + 4 ≤ (2*K+4)*(4*D+1)^w := by
  induction w generalizing p d with
  | zero =>
    have := h.north_base
    rw [Nat.pow_zero,Nat.mul_one]
    omega
  | succ w ih =>
    let B := (2*K+4)*(4*D+1)^w
    have hB : 2*K+4 ≤ B := by
      apply Nat.le_mul_of_pos_right
      exact Nat.pow_pos (by omega)
    have hrow := row_bound (s:=s) (n:=n) (p:=p) (d:=d) (K:=K) (B:=B)
      (h.east (p.1+d,p.2) rfl (by simp) (by simp;omega)) (by
        intro x hx hh
        let e := (p.1+d-x).toNat
        have he : e ≤ D := by dsimp [e]; omega
        have hw : Walls s n (x,p.2+1) e w K := by
          constructor
          · intro q hq hl hu
            simp only at hq hl hu
            apply h.east q <;> dsimp [e] at * <;> omega
          · intro q hq hl hu
            simp only at hq hl hu
            apply h.north q <;> dsimp [e] at * <;> omega
        exact ih hw he)
    have := (port_axes s p n).1
    have hmul := Nat.mul_le_mul_right (2*B) hd
    rw [Nat.pow_succ,← Nat.mul_assoc]
    change (visitTimes s p n).length + 4 ≤ B*(4*D+1)
    rw [Nat.mul_comm B,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rw [Nat.mul_left_comm D 2 B] at hmul
    omega

/-- Joint recurrence for the two ports pointing away from the bounding
sides. Keeping the north charge as an edge count rather than an entire
neighbor visit count preserves symmetry between the two coordinates. -/
theorem port_step (s : State) (p : Point) (n : Nat) :
    port s p .west n ≤ port s (move p .east) .west n +
      2 * port s (move p .north) .south n + 7 ∧
    port s p .south n ≤ 2 * port s (move p .east) .west n +
      port s (move p .north) .south n + 7 := by
  have he := port_adjacent s p .east n
  have hn := port_adjacent s p .north n
  simp only [opp] at he hn
  have := port_axes s p n
  have := color_charge s p n
  have := visits_le_twice_color_add_one s p (!upperColor s p) n
  omega

/-- A geometric path of r northeast grid steps, every one of whose r+1
vertices is visited more than K times. No temporal order is imposed. -/
inductive HotPath (s : State) (n K : Nat) : Point → Nat → Prop
  | here {p : Point} : K < (visitTimes s p n).length → HotPath s n K p 0
  | east {p : Point} {r : Nat} : K < (visitTimes s p n).length →
      HotPath s n K (move p .east) r → HotPath s n K p (r+1)
  | north {p : Point} {r : Nat} : K < (visitTimes s p n).length →
      HotPath s n K (move p .north) r → HotPath s n K p (r+1)

theorem HotPath.start {r : Nat} (h : HotPath s n K p r) :
    K < (visitTimes s p n).length := by
  cases h <;> assumption

theorem HotPath.finish {r : Nat} (h : HotPath s n K p r) :
    ∃ q : Point, p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ weight q = weight p + r ∧
      K < (visitTimes s q n).length := by
  induction h with
  | here h => exact ⟨_,Int.le_refl _,Int.le_refl _,by simp,h⟩
  | east _ _ ih | north _ _ ih =>
    obtain ⟨q,hx,hy,hw,hq⟩ := ih
    refine ⟨q,?_,?_,?_,hq⟩ <;> simp only [move,weight] at hx hy hw ⊢ <;> omega

/-- Paths can terminate at different levels. A barrier of low-visit
cells anywhere along every such path is sufficient. -/
theorem geometric {r : Nat} (h : ¬HotPath s n K p r) :
    port s p .west n + 4 ≤ (K+4)*3^r ∧
    port s p .south n + 4 ≤ (K+4)*3^r ∧
    (visitTimes s p n).length + 8 ≤ 2*((K+4)*3^r) := by
  have base {a : Nat} {q : Point} (hq : (visitTimes s q n).length ≤ K) :
      port s q .west n + 4 ≤ (K+4)*3^a ∧
      port s q .south n + 4 ≤ (K+4)*3^a ∧
      (visitTimes s q n).length + 8 ≤ 2*((K+4)*3^a) := by
    have hm : K+4 ≤ (K+4)*3^a :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have := port_axes s q n
    omega
  induction r generalizing p with
  | zero => exact base (Nat.le_of_not_gt (fun hv => h (.here hv)))
  | succ r ih =>
    by_cases hv : K < (visitTimes s p n).length
    · have he := (ih (p:=move p .east) (fun ha => h (.east hv ha))).1
      have hn := (ih (p:=move p .north) (fun ha => h (.north hv ha))).2.1
      have h₁ := port_step s p n
      have h₂ := (port_axes s p n).1
      have h₃ := port_adjacent s p .east n
      simp only [opp] at h₃
      rw [Nat.pow_succ,← Nat.mul_assoc]
      omega
    · exact base (Nat.le_of_not_gt hv)

theorem hot_path_of_many_visits {r : Nat}
    (h : 2*((K+4)*3^r) < (visitTimes s p n).length + 8) : HotPath s n K p r :=
  Classical.byContradiction (fun hc => Nat.not_lt_of_ge (geometric hc).2.2 h)

theorem Walls.no_hot_path (h : Walls s n p d w K) : ¬HotPath s n K p (d+w) := by
  induction w generalizing d p with
  | zero => exact fun hp => Nat.not_lt_of_ge h.north_base hp.start
  | succ w ihw =>
    induction d generalizing p with
    | zero => exact fun hp => Nat.not_lt_of_ge h.east_base hp.start
    | succ d ihd =>
      intro hp
      cases hp with
      | east _ he =>
        change HotPath s n K (move p .east) (d+1+w) at he
        rw [show d+1+w = d+(w+1) by omega] at he
        exact ihd h.right he
      | north _ hn => exact ihw h.above hn

theorem Walls.geometric (h : Walls s n p d w K) :
    port s p .west n + 4 ≤ (K+4)*3^(d+w) ∧
    port s p .south n + 4 ≤ (K+4)*3^(d+w) ∧
    (visitTimes s p n).length + 8 ≤ 2*((K+4)*3^(d+w)) :=
  AxialCurrent.geometric h.no_hot_path

end LangtonsAnt.AxialCurrent

