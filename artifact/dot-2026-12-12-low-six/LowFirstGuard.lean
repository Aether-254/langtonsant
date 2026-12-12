import LowStandardGuard
import LowWall

/-!
# First additional mark in the reversed comparison

The two initial boards may share any number of marks. At the first
discrepancy the actual orbit reads black, while the comparison cell
was initially white. Only the former fact is needed by the guard.
-/
namespace LangtonsAnt.LowBlack
open TraceHull

structure BlackContact (u v : State) (i : Nat) : Prop where
  pos : v.pos = u.pos
  dir : v.dir = u.dir
  before : ∀ j < i, v.board (run u j).pos = u.board (run u j).pos
  different : v.board (run u i).pos ≠ u.board (run u i).pos
  black : v.board (run u i).pos = true

theorem BlackContact.next {u v : State} {i : Nat} (h : BlackContact u v i) :
    (run v (i+1)).pos = blackNext (run u i) := by
  let mask := fun p => u.board p ^^ v.board p
  have hm : ∀ j < i, mask (run u j).pos = false := by
    intro j hj
    simp [mask,h.before j hj]
  have he : perturb mask u = v := by
    have hb : (fun p => u.board p ^^ mask p) = v.board := by
      funext p
      unfold mask
      cases u.board p <;> cases v.board p <;> rfl
    unfold perturb
    rw [hb,← h.pos,← h.dir]
  have hx := run_perturb_avoids mask u i hm
  rw [he] at hx
  have hp : (run v i).pos = (run u i).pos := by rw [hx];rfl
  have hd : (run v i).dir = (run u i).dir := by rw [hx];rfl
  have hb := (protected_mark h.pos h.dir i h.before h.different).trans h.black
  rw [run_succ]
  simp only [step,hp,hb,hd,blackNext]

theorem Guard.obstruction {u v : State} {i n T : Nat} {q : Point} (h : Guard u T)
    (hc : BlackContact u v i) (hl : T ≤ i) (hi : i < n)
    (hb : ∀ z, Mark v (run v n) z → Box (run u i).pos q z) :
    False := by
  apply h i hl q
  · intro j hj
    have hp := track hc.pos hc.dir j (fun t ht => hc.before t (by omega))
    rw [← hp]
    exact trace_in_box hb j (by omega)
  · rw [← hc.next]
    exact trace_in_box hb (i+1) (by omega)

namespace Cluster

theorem first_reversed {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (J : Nat) :
    ∃ T, ∀ n ≥ T, c.sel n →
      ∃ i ≥ J, i < n ∧ BlackContact (back c.core) (back (run s n)) i := by
  obtain ⟨U,hU⟩ := c.stabilizes ((List.range J).map fun j => (run (back c.core) j).pos)
  obtain ⟨V,hV⟩ := c.blockers hf J
  refine ⟨U+V,fun n hn hs => ?_⟩
  obtain ⟨_,_,t,_,ht,_,_,hb,hb'⟩ := hV n (by omega) hs
  let m := fun p => decide ((run s n).board p ≠ c.core.board p)
  have hh : m (run (back c.core) t).pos = true := by
    apply decide_eq_true
    rw [hb]
    change true ≠ decide ((run (back c.core) t).pos ∈ c.marks)
    rw [decide_eq_false hb'];decide
  rcases firstContact_or_never m (back c.core) with ⟨i,hi⟩ | hnever
  · have hd : (run s n).board (run (back c.core) i).pos ≠ c.core.board (run (back c.core) i).pos :=
      of_decide_eq_true hi.1
    have hl : J ≤ i := Nat.le_of_not_lt fun h =>
      hd (hU n (by omega) hs _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))
    have hu : i ≤ t := by
      apply Nat.le_of_not_lt
      intro h
      have hg := hi.2 t h
      rw [hh] at hg
      contradiction
    refine ⟨i,hl,by omega,?_,?_,?_,hd,(c.extra hs hd).1⟩
    · simp only [back,core,(c.pose n hs).1,(c.pose n hs).2]
    · exact congrArg TimeReversal.oppositeC (c.pose n hs).2
    · intro j hj
      apply Classical.byContradiction
      intro he
      have hx : m (run (back c.core) j).pos = true := decide_eq_true he
      have hg := hi.2 j hj
      rw [hx] at hg
      contradiction
  · have := hnever t
    rw [hh] at this
    contradiction

end Cluster
end LangtonsAnt.LowBlack
