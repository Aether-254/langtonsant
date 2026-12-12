import LowPartners
import TimeReversal
import FirstContact

/-!
# Every low-black cluster forces two-sided obstruction

Fix a maximal core. Every sufficiently late selected snapshot contains
an extra black cell on the core's future trace and one on its reversed
trace. Both contacts can be forced arbitrarily far out in trace time.
They need not in general be different cells. This conclusion does not
assume any recurrence or drift properties of the core.
-/
namespace LangtonsAnt.LowBlack
open TimeReversal

/-- Move the reversed head back one step, preserving the entire board. -/
def back (s : State) : State :=
  ⟨s.board,move s.pos (oppositeC s.dir),oppositeC s.dir⟩

theorem back_run (s : State) (n : Nat) : run (back (run s n)) n = back s := by
  have he (t : State) : back t = step (reverseC t) := (step_reverseC t).symm
  have h := run_reverseC_run s 0 n
  rw [Nat.zero_add,run_zero] at h
  rw [he (run s n),he s]
  change run (run (reverseC (run s n)) 1) n = _
  rw [← run_add,Nat.add_comm,run_succ,h]

theorem track {u v : State} (hp : v.pos = u.pos) (hd : v.dir = u.dir)
    (n : Nat) (ha : ∀ j < n, v.board (run u j).pos = u.board (run u j).pos) :
    (run v n).pos = (run u n).pos := by
  let mask := fun p => u.board p ^^ v.board p
  have hmask : ∀ j < n, mask (run u j).pos = false := by
    intro j hj
    simp [mask,ha j hj]
  have hv : v = perturb mask u := by
    have hb : (fun p => u.board p ^^ mask p) = v.board := by
      funext p
      unfold mask
      cases u.board p <;> cases v.board p <;> rfl
    unfold perturb
    rw [hb,← hp,← hd]
  rw [hv,run_perturb_avoids _ _ _ hmask]
  rfl

theorem protected_mark {u v : State} (hp : v.pos = u.pos) (hd : v.dir = u.dir)
    (n : Nat) (ha : ∀ j < n, v.board (run u j).pos = u.board (run u j).pos)
    {p : Point} (he : v.board p ≠ u.board p) : (run v n).board p = v.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := fun j (hj : j<n) => ha j (by omega)
    have hx : (run v n).pos ≠ p := by
      rw [track hp hd n h]
      intro hh
      have ht := ha n (by omega)
      rw [hh] at ht
      exact he ht
    change flip (run v n).board (run v n).pos p = _
    rw [flip_other _ (Ne.symm hx)]
    exact ih h

namespace Cluster
variable {s : State} {k : Nat}

theorem touches_ahead (c : Cluster s k) {n : Nat} (hn : c.sel n)
    (hd : (run s n).board ≠ c.core.board) :
    ∃ i, (run s n).board (run c.core i).pos ≠ c.core.board (run c.core i).pos := by
  apply Classical.byContradiction
  intro hh
  have ha : ∀ i, (run s n).board (run c.core i).pos = c.core.board (run c.core i).pos :=
    fun i => Classical.byContradiction (fun h => hh ⟨i,h⟩)
  apply hd
  funext p
  apply Classical.byContradiction
  intro he
  obtain ⟨U,hU⟩ := c.stabilizes [p]
  obtain ⟨m,hm,hc⟩ := c.often (n+U)
  have hg := protected_mark (u := c.core) (c.pose n hn).1 (c.pose n hn).2 (m-n)
    (fun i _ => ha i) he
  rw [← run_add,show n+(m-n)=m by omega] at hg
  exact he (hg.symm.trans (hU m (by omega) hc p (by simp)))

theorem touches_behind (c : Cluster s k) {n : Nat} (hn : c.sel n)
    (hd : (run s n).board ≠ c.core.board)
    (hs : ∀ p, s.board p = true → (run s n).board p = c.core.board p) :
    ∃ i < n, (run s n).board (run (back c.core) i).pos ≠
      c.core.board (run (back c.core) i).pos := by
  apply Classical.byContradiction
  intro hh
  have ha : ∀ i < n, (run s n).board (run (back c.core) i).pos =
      c.core.board (run (back c.core) i).pos :=
    fun i hi => Classical.byContradiction (fun h => hh ⟨i,hi,h⟩)
  apply hd
  funext p
  apply Classical.byContradiction
  intro he
  have hpos : (back (run s n)).pos = (back c.core).pos := by
    simp only [back,core,(c.pose n hn).1,(c.pose n hn).2]
  have hg := protected_mark (u := back c.core) (v := back (run s n)) hpos
    (congrArg oppositeC (c.pose n hn).2) n ha he
  rw [back_run] at hg
  have hb : s.board p = true := hg.trans (c.extra hn he).1
  exact he (hs p hb)

/-- The selected snapshot contains both blockers simultaneously. -/
theorem blockers (c : Cluster s k) (hf : FiniteSupport s.board) (J : Nat) :
    ∃ U, ∀ n ≥ U, c.sel n → ∃ i ≥ J, ∃ j ≥ J, j < n ∧
      (run s n).board (run c.core i).pos = true ∧ (run c.core i).pos ∉ c.marks ∧
      (run s n).board (run (back c.core) j).pos = true ∧ (run (back c.core) j).pos ∉ c.marks := by
  obtain ⟨xs,hx⟩ := hf
  let path := fun (u : State) => (List.range J).map (fun i => (run u i).pos)
  obtain ⟨T,hT⟩ := c.stabilizes (xs ++ path c.core ++ path (back c.core))
  obtain ⟨V,hV⟩ := c.eventually_different
  refine ⟨T+V,fun n hn hs => ?_⟩
  have hc := hT n (by omega) hs
  have hd := hV n (by omega)
  obtain ⟨i,hi⟩ := c.touches_ahead hs hd
  obtain ⟨j,hj,hj'⟩ := c.touches_behind hs hd (fun p hp => hc p (by simp [hx p hp]))
  refine ⟨i,?_,j,?_,hj,(c.extra hs hi).1,(c.extra hs hi).2,c.extra hs hj'⟩
  · exact Nat.le_of_not_lt (fun h => hi (hc _ (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)))))))
  · exact Nat.le_of_not_lt (fun h => hj' (hc _ (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩)))))

end Cluster
end LangtonsAnt.LowBlack
