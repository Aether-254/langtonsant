import TipPump

/-!
# Explicit time and drift bounds for an odd-gap physical prefix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {m n i k : Nat} {s : State} {X Y : Int}

theorem snap_bound (p : Trail m false s X Y n) (hm : 0<m) (hi : 2*i<n) :
    snapshot m s X Y i<cap m :=
  key_lt (first (shift p (i:=i) (by omega)) (by omega)) hm

theorem snap_pump (p : Trail m false s X Y n)
    (hm : 0<m) (hk : 0<k) (hn : 2*(i+k)<n)
    (he : snapshot m s X Y i=snapshot m s X Y (i+k)) :
    HighwayFrom s (ticks m i) (ticks m k) (k,-(k:Int)) := by
  apply highwayFrom_run
  have hp := shift p (i:=i) (by omega)
  apply pump hp hm hk (by omega)
  unfold snapshot at he ⊢
  rw [←run_add,←ticks_add,
      show X+↑i+↑k=X+↑(i+k) by omega,show Y-↑i-↑k=Y-↑(i+k) by omega]
  exact he

/-- The period starts within the *given* prefix, and its first copy
finishes inside that prefix. Nothing is assumed beyond the last interval. -/
theorem repetition (p : Trail m false s X Y n) (hm : 0<m) (hn : 2*cap m<n) :
    ∃ i k, 0<k ∧ i+k≤cap m ∧
      HighwayFrom s (ticks m i) (ticks m k) (k,-(k:Int)) := by
  obtain ⟨i,j,hij,hj,he⟩ := repeat_index
    (f:=snapshot m s X Y) (N:=cap m) fun i hi => snap_bound p hm (by omega)
  refine ⟨i,j-i,by omega,by omega,snap_pump p hm (by omega) (by omega) ?_⟩
  rwa [Nat.add_sub_of_le (by omega)]

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.snap_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.snap_pump
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.repetition
