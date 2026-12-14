import PaletteSettles
import WidthTenConjecture
import DiagonalStripVisits

/-!
# Eventual stabilization and the finite positive witness

The cutoff in the stabilization theorem is existential, not an
effective negative test. Positives can instead be certified at sight
by checking the explicit radius comparison in the witness theorem.
-/
namespace LangtonsAnt.Palette
open DiagonalStrip
set_option maxHeartbeats 0

private theorem eastward {s : State} (hs : EventuallyStandard s) :
    ∃ r : Direction, ∃ B : Int, ∃ T : Nat,
      (∀ i≥T, B≤weight (run (rotateState r s) i).pos ∧
        weight (run (rotateState r s) i).pos≤B+13) ∧ EscapesEast (rotateState r s) := by
  obtain ⟨r,B,T,h⟩ := WidthTen.standard_captured_ten hs
  have hb : ∀ i≥T, B≤weight (run (rotateState r s) i).pos ∧
      weight (run (rotateState r s) i).pos≤B+(10:Nat) := by
    intro i hi
    have g := h i hi
    omega
  rcases strip_tail_escapes_one_end _ B 10 T hb with he|hw
  · exact ⟨r,B,T,fun i hi => by have g := h i hi;omega,he⟩
  let u := r.right.right
  have neg (i : Nat) :
      (run (rotateState u s) i).pos.1= -(run (rotateState r s) i).pos.1 ∧
      (run (rotateState u s) i).pos.2= -(run (rotateState r s) i).pos.2 := by
    rw [rotate_run,rotate_run]
    unfold u
    cases r <;> simp [rotateState,rotatePoint,Direction.right]
  refine ⟨u,-B-10,T,?_,?_⟩
  · intro i hi
    have g := h i hi
    have k := neg i
    unfold weight at g ⊢
    omega
  intro x
  obtain ⟨N,g⟩ := hw (-x)
  refine ⟨N,?_⟩
  intro i hi
  have e := g i hi
  have k := neg i
  omega

theorem watch_late {s : FiniteState} (h : EventuallyStandard s.toState) :
    ∃ N, ∀ n≥N, watch (s.run n)=true := by
  obtain ⟨r,B,T,hb,he⟩ := eastward h
  rw [←FiniteState.toState_rotate] at hb he
  obtain ⟨N,hN⟩ := signal_late (s.rotate r) hb he
  refine ⟨N,?_⟩
  intro n hn
  apply watch_iff.mpr
  refine ⟨r,hN n hn _ ?_⟩
  rw [FiniteState.toState_rotate,FiniteState.toState_rotate,FiniteState.toState_run,rotate_run]

theorem watch_limit (rule : RouteRule) (s : FiniteState) :
    ∃ N, ∀ n≥N, (watch (s.run n)=true ↔ EventuallyStandard s.toState) := by
  by_cases h : EventuallyStandard s.toState
  · obtain ⟨N,hN⟩ := watch_late h
    exact ⟨N,fun n hn => ⟨fun _ => h,fun _ => hN n hn⟩⟩
  obtain ⟨N,hN⟩ := radius_grows s (2*radius s)
  refine ⟨N,?_⟩
  intro n hn
  exact ⟨fun good => watch_sound rule ⟨n,(s.toState_run n).symm⟩
    (Nat.le_of_lt (hN n hn)) good,fun e => (h e).elim⟩

theorem watch_witness (rule : RouteRule) (s : FiniteState) :
    EventuallyStandard s.toState ↔
      ∃ n, 2*radius s≤radius (s.run n) ∧ watch (s.run n)=true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := watch_late h
    obtain ⟨M,hM⟩ := radius_grows s (2*radius s)
    exact ⟨N+M,Nat.le_of_lt (hM _ (by omega)),hN _ (by omega)⟩
  rintro ⟨n,large,yes⟩
  exact watch_sound rule ⟨n,(s.toState_run n).symm⟩ large yes

private theorem finite_form (s : State) (hf : FiniteSupport s.board) :
    ∃ f : FiniteState, f.toState=s := by
  obtain ⟨ps,hp⟩ := hf
  refine ⟨⟨ps.filter s.board,s.pos,s.dir⟩,?_⟩
  have hb : (fun p => decide (p∈ps.filter s.board))=s.board := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hp p h,h⟩⟩
  simp only [FiniteState.toState,hb]

theorem all_late (rule : RouteRule) :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, ∀ n≥N, watch (s.run n)=true := by
  constructor
  · intro h s
    exact watch_late (h s.toState s.finiteSupport)
  intro h s hs
  obtain ⟨f,e⟩ := finite_form s hs
  rw [←e]
  obtain ⟨N,yes⟩ := h f
  obtain ⟨M,exactly⟩ := watch_limit rule f
  exact (exactly (M+N) (by omega)).mp (yes _ (by omega))

#print axioms watch_late
#print axioms watch_limit
#print axioms watch_witness
#print axioms all_late
end LangtonsAnt.Palette
