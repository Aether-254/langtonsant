import PaletteEnvelope
import HighwayEntrance
import FiniteAnt

/-!
# An executable capture test using only two finite snapshots

The input states must really belong to the same trajectory in order.
Their elapsed time is not needed by the test. No strip, width or parity
premise is used. The route lemma is supplied by the detector adapter.
-/
namespace LangtonsAnt.Palette
open TraceHull
set_option maxHeartbeats 0

def RouteRule : Prop :=
  ∀ {s : State} {n : Nat} {X : Int}, ¬EventuallyStandard s → s.pos.1<X-5 →
    (∀ p : Point, X-5≤p.1 → s.board p=false) → Road s n X

theorem from_scan (rule : RouteRule) {s : State} {n N : Nat}
    {ps : List Point} {X : Int} (hn : n≤N)
    (start : s.pos.1<X-5) (fresh : ∀ p : Point, X-5≤p.1 → s.board p=false)
    (reach : X+17≤(run s n).pos.1) (hs : Changes s (run s N) ps)
    (pass : scan s (run s N) X ps=true) : EventuallyStandard s := by
  apply Classical.byContradiction
  intro ns
  have bad := (rule ns start fresh).scan_fails hn start reach hs
  rw [bad] at pass
  contradiction

def test (X : Int) (s t : FiniteState) : Bool :=
  decide (s.pos.1<X-5) && s.black.all (fun p => decide (p.1<X-5)) &&
    (decide (X+17≤t.pos.1) || t.black.any (fun p => decide (X+17≤p.1))) &&
    scan s.toState t.toState X (s.black++t.black)

private theorem union_changes (s t : FiniteState) :
    Changes s.toState t.toState (s.black++t.black) := by
  intro p ne
  by_cases e : p∈s.black
  · exact List.mem_append.mpr (Or.inl e)
  by_cases f : p∈t.black
  · exact List.mem_append.mpr (Or.inr f)
  simp [FiniteState.toState,e,f] at ne

/-- The only semantic relation required of the two snapshots is that
the second is a later state on the same orbit, with no time bound. -/
theorem from_test (rule : RouteRule) {s t : FiniteState} {X : Int}
    (later : ∃ N, run s.toState N=t.toState)
    (pass : test X s t=true) : EventuallyStandard s.toState := by
  obtain ⟨N,hN⟩ := later
  unfold test at pass
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true] at pass
  obtain ⟨⟨⟨start,empty⟩,far⟩,ok⟩ := pass
  have fresh : ∀ p : Point, X-5≤p.1 → s.toState.board p=false := by
    intro p hp
    have off : p∉s.black := fun e => by have h := empty p e;omega
    simp [FiniteState.toState,off]
  have reach : ∃ n≤N, X+17≤(run s.toState n).pos.1 := by
    rcases far with h|⟨p,hp,he⟩
    · exact ⟨N,by omega,by rw [hN];exact h⟩
    by_cases seen : ∃ k<N, (run s.toState k).pos=p
    · obtain ⟨k,hk,e⟩ := seen
      exact ⟨k,by omega,by rw [e];exact he⟩
    have h := untouched s.toState N p (fun i hi h => seen ⟨i,hi,h⟩)
    rw [hN,fresh p (by omega)] at h
    simp [FiniteState.toState,hp] at h
  obtain ⟨n,hn,h⟩ := reach
  exact from_scan rule hn start fresh h (ps:=s.black++t.black)
    (by rw [hN];exact union_changes s t) (by rw [hN];exact ok)

theorem from_run (rule : RouteRule) {s : FiniteState} {N : Nat} {X : Int}
    (pass : test X s (s.run N)=true) : EventuallyStandard s.toState :=
  from_test rule ⟨N,(s.toState_run N).symm⟩ pass

#print axioms from_scan
#print axioms from_test
#print axioms from_run
end LangtonsAnt.Palette
