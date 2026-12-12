import HammingOne
import TraceHull

/-!
# A return to the same pose pays in every closed quadrant

In the absence of a change northeast of that pose, trace-hull domination
forbids both its north and east neighbors throughout the segment. The
last incoming step supplies the missing predecessor of the initial pose.
Thus every visit reads the same color, a contradiction since the color
at the pose also had to return. No initial support hypothesis is used.
-/
namespace LangtonsAnt.Hamming
open TraceHull

def Quadrant (r : Direction) (p q : Point) : Prop :=
  (rotatePoint r p).1 ≤ (rotatePoint r q).1 ∧ (rotatePoint r p).2 ≤ (rotatePoint r q).2

private theorem closed_peak {s : State} {n : Nat} (hn : 0 < n)
    (hp : (run s n).pos = s.pos) (hd : (run s n).dir = s.dir)
    (hc : ∀ p : Point, s.pos.1 ≤ p.1 → s.pos.2 ≤ p.2 → s.board p = (run s n).board p) :
    False := by
  have low {j : Nat} {d : Direction} (hj : j ≤ n)
      (h : move (run s j).pos d = s.pos ∨ move s.pos d = (run s j).pos) :
      weight (run s j).pos ≤ weight s.pos := by
    apply Int.le_of_not_gt
    intro hh
    have hxy : s.pos.1 ≤ (run s j).pos.1 ∧ s.pos.2 ≤ (run s j).pos.2 := by
      rcases h with he | he <;>
        have hx := congrArg Prod.fst he <;> have hy := congrArg Prod.snd he <;>
        cases d <;> simp only [weight,move] at hx hy hh <;> omega
    obtain ⟨i,_,hx,hy,hm⟩ := northeast s n j hj
    rcases hm with he | he | he
    · rw [he] at hx hy
      unfold weight at hh
      omega
    · rw [he,hp] at hx hy
      unfold weight at hh
      omega
    · exact he (hc _ (by omega) (by omega))
  have read (i : Nat) (hi : i < n) (he : (run s i).pos = s.pos) :
      (run s i).board s.pos = !s.dir.horizontal := by
    obtain ⟨j,hj,hm⟩ : ∃ j ≤ n, move (run s j).pos (run s i).dir = s.pos := by
      cases i with
      | zero =>
        obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
        refine ⟨m,by omega,?_⟩
        rw [run_zero,← hd]
        exact hp
      | succ j => exact ⟨j,by omega,he⟩
    have ht : move s.pos (turn ((run s i).board s.pos) (run s i).dir) = (run s (i+1)).pos :=
      by rw [← he];rfl
    have hu : weight (move s.pos (turn ((run s i).board s.pos) (run s i).dir)) ≤
        weight s.pos := by
      rw [ht]
      exact low (by omega) (Or.inr ht)
    have hax := same_cell_same_axis s (m := i) (n := 0) he
    exact (corner_color hm (low hj (Or.inl hm)) hu).trans (congrArg Bool.not hax)
  rcases fixed_read s n s.pos (!s.dir.horizontal) read with ha | ⟨ha,hb,_⟩
  · exact ha 0 hn rfl
  · have hx := hc s.pos (Int.le_refl _) (Int.le_refl _)
    rw [ha,hb] at hx
    cases h : s.dir.horizontal <;> simp [h] at hx

theorem quadrant_change {s : State} {n : Nat} (hn : 0 < n)
    (hp : (run s n).pos = s.pos) (hd : (run s n).dir = s.dir) (r : Direction) :
    ∃ q, Quadrant r s.pos q ∧ s.board q ≠ (run s n).board q := by
  apply Classical.byContradiction
  intro h
  apply closed_peak (s := rotateState r s) hn
  · rw [rotate_run];simp [rotateState,hp]
  · rw [rotate_run];simp [rotateState,hd]
  intro p hx hy
  rw [rotate_run]
  apply Classical.byContradiction
  intro he
  apply h
  refine ⟨rotatePoint (inverseRotation r) p,?_,he⟩
  rw [Quadrant,inverse_rotatePoint]
  exact ⟨hx,hy⟩

/-- Complete agreement with a reference in one closed quadrant,
including its vertex. -/
def Clear (c : Board) (r : Direction) (u : State) : Prop :=
  ∀ q, Quadrant r u.pos q → u.board q = c q

theorem clear_unique (s : State) {c : Board} {r : Direction} {i j : Nat}
    (hi : Clear c r (run s i)) (hj : Clear c r (run s j))
    (hp : (run s i).pos = (run s j).pos) (hd : (run s i).dir = (run s j).dir) :
    i = j := by
  have aux {a b : Nat} (ha : Clear c r (run s a)) (hb : Clear c r (run s b))
      (hx : (run s a).pos = (run s b).pos) (hy : (run s a).dir = (run s b).dir)
      (hab : a < b) : False := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
    rw [run_add] at hb hx hy
    obtain ⟨q,hq,he⟩ := quadrant_change (n := n) (by omega) hx.symm hy.symm r
    exact he ((ha q hq).trans (hb q (hx ▸ hq)).symm)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (aux hi hj hp hd h).elim
  · exact h
  · exact (aux hj hi hp.symm hd.symm h).elim

end LangtonsAnt.Hamming
