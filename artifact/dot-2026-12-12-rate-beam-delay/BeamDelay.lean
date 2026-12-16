import BeamScreen

/-!
# Arbitrarily long exactly repeating positive masks before a delayed axis emerges
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

/-- T is fixed. N counts successful comparisons; the first failure lies
in the next P comparisons, then the actual P-clock is in force. -/
structure Delay (v : View) (T P N x y : Nat) : Prop where
  early : ∀ t≥T, t≤T+N → count v t P=x
  same : ∀ t≥T, t<T+N → lamp v (t+P)=lamp v t
  surprise : ∃ t, T+N≤t ∧ t<T+N+P ∧ lamp v t=false ∧ lamp v (t+P)=true
  late : ∀ t≥T+N+P, count v t P=x+y
  onward : SignalCycle v.s v.a v.b v.c v.d (T+N+P) P

variable {v : View} {T U P N x y t : Nat} {w : Point}

theorem Delay.not_cycle (h : Delay v T P N x y) (ht : t≤T+N) :
    ¬SignalCycle v.s v.a v.b v.c v.d t P := by
  intro hc
  obtain ⟨j,hj,_,ha,hb⟩ := h.surprise
  have he : lamp v (j+P)=lamp v j := hc j (by omega)
  simp [ha,hb] at he

theorem count_mismatch (v : View) (t P : Nat)
    (h : count v t P≠count v (t+P) P) :
    ∃ j, t≤j ∧ j<t+P ∧ lamp v j≠lamp v (j+P) := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply congrArg List.length
  unfold events
  apply List.filter_congr
  intro i hi
  have := List.mem_range.mp hi
  rw [Nat.add_right_comm t P i]
  exact Classical.byContradiction (fun he => hn ⟨t+i,by omega,by omega,he⟩)

theorem delayed (h : HighwayFrom v.s U P w) (hy : w.2≠0) :
    ∃ T≥U+P, ∀ N, Delay (screen v (T+N+P)) T P N w.1.natAbs w.2.natAbs := by
  obtain ⟨A,ha,he⟩ := width_transport h v.a v.b
  obtain ⟨B,_,hh,hc⟩ := event_schedule h v.a v.b v.c v.d
  let T := max A B
  have hfull (t : Nat) (ht : T≤t) : count v t P=mileage w := by
    have he := hc t (by unfold T at ht;omega) 1
    rw [Nat.mul_one,Nat.one_mul] at he
    exact he
  have hx : AxisClock v.s v.a v.b T P := by
    intro t ht
    have hw := he (t+1) (by unfold T at ht;omega)
    rw [Nat.add_right_comm,width_step,width_step,he t (by unfold T at ht;omega)] at hw
    cases h1 : newColumn v.s v.a v.b t <;> cases h2 : newColumn v.s v.a v.b (t+P) <;>
      simp [h1,h2] at hw <;> first | rfl | omega
  refine ⟨T,by unfold T;omega,?_⟩
  intro N
  let R := T+N+P
  have early (n : Nat) (hn : T≤n) (hu : n≤T+N) :
      count (screen v R) n P=w.1.natAbs := by
    rw [screen_count v (by unfold R;omega)]
    unfold rise
    rw [he n (by unfold T at hn;omega),Nat.add_sub_cancel_left]
  have late (n : Nat) (hn : R≤n) :
      count (screen v R) n P=w.1.natAbs+w.2.natAbs := by
    change _=mileage w
    rw [←hfull n (by unfold R at hn;omega)]
    apply congrArg List.length
    unfold events
    apply List.filter_congr
    intro j _
    exact screen_late v (by omega)
  refine ⟨early,?_,?_,late,?_⟩
  · intro t ht hu
    rw [screen_early v (by omega),screen_early v (by omega),hx _ ht]
  · have hm : count (screen v R) (T+N) P≠count (screen v R) (T+N+P) P := by
      rw [early _ (by omega) (Nat.le_refl _),late _ (Nat.le_refl _)]
      omega
    obtain ⟨j,hj,hu,hj'⟩ := count_mismatch _ _ _ hm
    refine ⟨j,hj,hu,?_⟩
    have hw : lamp (screen v R) (j+P)=lamp v j :=
      (screen_late v (by unfold R;omega)).trans (hh j (by unfold T at hj;omega))
    have hz := screen_early v (t:=j) (R:=R) hu
    rw [hw,hz] at hj'
    change newColumn v.s v.a v.b j≠(_ || _) at hj'
    rw [hw,hz]
    unfold lamp record
    cases h1 : newColumn v.s v.a v.b j <;>
      cases h2 : newColumn (rotateState .east v.s) v.c v.d j <;> simp [h1,h2] at hj' ⊢
  intro t ht
  change lamp (screen v R) (t+P)=lamp (screen v R) t
  rw [screen_late v (by unfold R;omega),screen_late v ht]
  exact hh t (by unfold T at ht;omega)

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Delay.not_cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.count_mismatch
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.delayed
