import BasinDeltaRatio

/-!
# Actual diagonal highways: both walls

The upper wall estimate uses a quarter turn, not an unsupported
reflection of Langton's rule. Both four-rank counts are expressed
against the original rank and original phase indices.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

variable {v : Point} {T : Nat}

theorem onward (h : HighwayFrom s T P v) (p : 0<P) (a : 0<k)
    (x : v.1=(k:Int)) (e : v.1+sign q v.2=0) :
    March (run s T) q P k := by
  refine ⟨p,a,?_⟩
  intro i
  have u := (h (T+i) (by omega)).1
  unfold rank height
  rw [Nat.add_comm P i,←run_add,←run_add,←Nat.add_assoc,u]
  dsimp only
  cases q <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega

theorem March.turned (h : March s q P k) : March (rotateState (Grid.roll q) s) (!q) P k := by
  refine ⟨h.length,h.speed,?_⟩
  intro i
  rw [rank_turned,rank_turned,(h.step i).2]
  refine ⟨?_,rfl⟩
  rw [rotate_run,rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1]
  have u := h.step i
  unfold rank height at u
  omega

theorem turn_phases (s : State) (q : Bool) (P : Nat) (r d : Int) :
    phases (rotateState (Grid.roll q) s) (!q) P (-r) d = phases s q P (r-d) d := by
  apply List.filter_congr
  intro i _
  simp only [rank_turned,decide_eq_decide]
  omega

theorem March.lower (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → r≤rank s q i) :
    8*(phases s q P r 0).length≤(phases s q P r 3).length ∧
    36*(phases s q P r 0).length≤3*(phases s q P r 3).length+8*k := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut f
  exact h.rate (X:=X) c e

theorem March.upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) :
    8*(phases s q P r 0).length≤(phases s q P (r-3) 3).length ∧
    36*(phases s q P r 0).length≤3*(phases s q P (r-3) 3).length+8*k := by
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have v := h.turned.lower (finiteSupport_rotate f _) m
  simpa only [turn_phases,Int.sub_zero] using v

end LangtonsAnt.Basin.Delta
