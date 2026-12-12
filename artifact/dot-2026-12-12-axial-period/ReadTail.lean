import RecordThirty
import RootTail

/-!
# Reading one bit versus tracking poses

For any initial board, even of infinite support, a positive eventual
period of the read sequence already translates the pose from the same
starting time. No heading restoration needs to be imposed: any other
quarter-turn would give a bounded fourfold orbit.

For diagonal shifts of magnitude two and period 104, any other eventual
read period is a multiple of 104.
-/

namespace LangtonsAnt

namespace ReadTail

theorem align (d e : Direction) : ∃ r, e = rotateDir r d := by
  cases d <;> cases e <;>
    first | exact ⟨.north, rfl⟩ | exact ⟨.east, rfl⟩ |
      exact ⟨.south, rfl⟩ | exact ⟨.west, rfl⟩

theorem rigid {s : State} {T P : Nat}
    (h : ∀ n, T ≤ n → readColor s (n+P) = readColor s n) :
    ∃ r v, ∀ n, T ≤ n →
      (run s (n+P)).pos = addPoint v (rotatePoint r (run s n).pos) ∧
      (run s (n+P)).dir = rotateDir r (run s n).dir := by
  obtain ⟨r, hr⟩ := align (run s T).dir (run s (T+P)).dir
  let v := subPoint (run s (T+P)).pos (rotatePoint r (run s T).pos)
  refine ⟨r,v,?_⟩
  intro n hn
  induction hn with
  | refl =>
    refine ⟨?_,hr⟩
    unfold v
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  | @step n hn ih =>
    have hd : (run s (n+P+1)).dir = rotateDir r (run s (n+1)).dir := by
      change turn (readColor s (n+P)) (run s (n+P)).dir =
        rotateDir r (turn (readColor s n) (run s n).dir)
      rw [h n hn, ih.2, rotateDir_turn]
    rw [show n.succ+P = n+P+1 by omega]
    refine ⟨?_,hd⟩
    change move (run s (n+P)).pos (run s (n+P+1)).dir =
      addPoint v (rotatePoint r (move (run s n).pos (run s (n+1)).dir))
    rw [ih.1, hd, move_addPoint, rotatePoint_move]

theorem fourfold {s : State} {T P : Nat} {r : Direction} {v : Point}
    (h : ∀ n, T ≤ n →
      (run s (n+P)).pos = addPoint v (rotatePoint r (run s n).pos) ∧
      (run s (n+P)).dir = rotateDir r (run s n).dir)
    (hr : r ≠ .north) : HighwayFrom s T (4*P) (0,0) := by
  intro n hn
  rw [show n+4*P = n+P+P+P+P by omega]
  have h1 := h n hn
  have h2 := h (n+P) (by omega)
  have h3 := h (n+P+P) (by omega)
  have h4 := h (n+P+P+P) (by omega)
  rw [h4.1, h3.1, h2.1, h1.1, h4.2, h3.2, h2.2, h1.2]
  constructor
  · cases r <;> first | contradiction | apply Prod.ext <;>
      simp only [rotatePoint, addPoint] <;> omega
  · cases r <;> cases (run s n).dir <;> rfl

end ReadTail

theorem highwayFrom_iff_reads {s : State} {T P : Nat} :
    (∃ v, HighwayFrom s T P v) ↔ ∀ n, T ≤ n → readColor s (n+P) = readColor s n := by
  constructor
  · rintro ⟨v,h⟩ n hn
    exact h.reads_periodic hn
  · intro h
    by_cases hp : P = 0
    · subst P
      exact ⟨(0,0), fun n _ => by simp⟩
    obtain ⟨r,v,hr⟩ := ReadTail.rigid h
    have hn : r = .north := by
      by_cases hh : r = .north
      · exact hh
      · exact False.elim ((ReadTail.fourfold hr hh).drift_ne_zero (by omega) rfl)
    subst r
    refine ⟨v, ?_⟩
    intro n hn
    obtain ⟨hx,hd⟩ := hr n hn
    exact ⟨by rw [hx]; apply Prod.ext <;> simp [addPoint, rotatePoint, Int.add_comm], hd⟩

theorem HighwayFrom.period_dvd_of_diagonal104 {s : State} {T U P : Nat} {v w : Point}
    (h : HighwayFrom s T 104 v) (hd : DiagonalDrift v) (h' : HighwayFrom s U P w) :
    104 ∣ P := by
  let x := fun n => (run s (T+U+n)).pos.1
  have hx (n) : x (n+104) = x n + v.1 := by
    unfold x
    rw [← Nat.add_assoc, (h _ (by omega)).1]
  have hy (n) : x (n+P) = x n + w.1 := by
    unfold x
    rw [← Nat.add_assoc, (h' _ (by omega)).1]
  have he := RootTail.shifts_commensurate hx hy
  have hc := h'.x_clock
  rcases hd.1 with hh | hh <;> rw [hh] at he <;> omega

theorem HighwayFrom.read_period_of_diagonal104 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hd : DiagonalDrift v) :
    (∃ U, ∀ n, U ≤ n → readColor s (n+P) = readColor s n) ↔ 104 ∣ P := by
  constructor
  · rintro ⟨U, hread⟩
    obtain ⟨w, hw⟩ := highwayFrom_iff_reads.mpr hread
    exact h.period_dvd_of_diagonal104 hd hw
  · rintro ⟨d,rfl⟩
    refine ⟨T, ?_⟩
    intro n hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h.reads_periodic (by omega)]
      exact ih

end LangtonsAnt

