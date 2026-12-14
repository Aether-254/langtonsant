import PigmentCoast

/-!
# Both midpoint interpretations eventually pass

The candidates need not have the correct heading. Their positions
each differ from the actual head by at most one step, so both fit in
a common slight enlargement of the tail strip.
-/
namespace LangtonsAnt.Pigment
open Palette BoardTrace
set_option maxHeartbeats 0

variable {s t : FiniteState} {C T n : Nat} {B : Int}

theorem far_remote (tr : Trace t B C)
    (far : 4*((C:Int)+B.natAbs+200)≤t.pos.1)
    (hi : weight t.pos≤B+10) : Remote t := by
  have e := extent_coast tr far
  unfold weight at hi
  unfold Remote
  cases hd : t.dir <;> simp [middle,FiniteState.toState,hd,move] <;> omega

theorem candidate_accepts (tr : Trace t B C)
    (far : 4*((C:Int)+B.natAbs+200)≤t.pos.1)
    (lo : B≤weight t.pos) (hi : weight t.pos≤B+10) (a : Int) :
    signal (candidate t.black (middle t.toState) a)=true := by
  let u := candidate t.black (middle t.toState) a
  have near : t.pos.1-1≤u.pos.1 ∧ u.pos.1≤t.pos.1+1 ∧
      weight t.pos-1≤weight u.pos ∧ weight u.pos≤weight t.pos+1 := candidate_close t a
  apply signal_of_footprint (t:=u) (B:=B-1) (C:=C)
  · intro p hp
    rcases List.mem_cons.mp hp with eq|black
    · rw [eq]
      right
      unfold Coastal
      omega
    rcases tr p black with old|coast
    · exact Or.inl old
    right
    unfold Coastal
    omega
  have x := tip_le (s:=u) (p:=u.pos) (by simp [points])
  omega

theorem Coast.lookout_late (h : Coast s.toState B T) :
    ∃ D, ∀ n≥D, ∀ t : FiniteState, run s.toState n=t.toState → lookout t.black=true := by
  obtain ⟨C,hC⟩ := h.trace
  obtain ⟨A,hA⟩ := h.east (4*((C:Int)+B.natAbs+200))
  obtain ⟨E,hE⟩ := extent_grows s (2*radius s)
  refine ⟨T+A+E,?_⟩
  intro n hn t rel
  have big := hE n (by omega)
  have size : 2*radius s≤extent t.black := by
    have eq := (s.toState_run n).trans rel
    have sub : extent (s.run n).black≤extent t.black := by
      apply radius_le
      intro p hp
      rcases List.mem_cons.mp hp with atHead|black
      · rw [atHead];simp [proxy,norm]
      apply within
      have k := congrArg (fun w => State.board w p) eq
      change decide (p∈(s.run n).black)=decide (p∈t.black) at k
      exact (decide_eq_decide.mp k).mp black
    omega
  have trace := hC n (by omega) t rel
  have far : 4*((C:Int)+B.natAbs+200)≤t.pos.1 := by
    have f := hA n (by omega)
    rw [rel] at f
    exact Int.le_of_lt f
  have height := h.height n (by omega)
  rw [rel] at height
  apply (lookout_iff rel size).mpr
  refine ⟨far_remote trace far height.2,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨candidate_accepts trace far height.1 height.2 0,
    candidate_accepts trace far height.1 height.2 1⟩

#print axioms far_remote
#print axioms candidate_accepts
#print axioms Coast.lookout_late
end LangtonsAnt.Pigment
