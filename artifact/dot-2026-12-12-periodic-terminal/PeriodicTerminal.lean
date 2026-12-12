import PeriodCutHistogram

namespace LangtonsAnt.FreshPieces

open EastExcursionReplay

theorem cut_coordinate_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) {e : Nat} (he : T≤e) (d : Bool) :
    cutOf s (e+P) d = cutOf s e d + v.1 := by
  have h₀ := congrArg Prod.fst (h e he).1
  have h₁ := congrArg Prod.fst (h (e+1) (by omega)).1
  change (run s (e+P)).pos.1=(run s e).pos.1+v.1 at h₀
  change (run s (e+1+P)).pos.1=(run s (e+1)).pos.1+v.1 at h₁
  cases d
  · exact h₀
  · unfold cutOf
    simp only [ite_true]
    rw [show e+P+1=e+1+P by omega,h₁]

theorem cut_heading_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) {e : Nat} (he : T≤e) :
    (run s (e+P+1)).dir=(run s (e+1)).dir := by
  rw [show e+P+1=e+1+P by omega]
  exact (h (e+1) (by omega)).2

def cutEvent (s : State) (X : Int) (d : Bool) (e : Nat) : Bool :=
  decide ((run s (e+1)).dir=cutDir d ∧ cutOf s e d=X)

def cutWindow (s : State) (T N : Nat) (X : Int) (d : Bool) : List Nat :=
  ((List.range N).map (T+·)).filter (cutEvent s X d)

theorem cutEvent_shift {s : State} {T P : Nat} {v : Point} (h : HighwayFrom s T P v)
    (X : Int) (d : Bool) {e : Nat} (he : T≤e) :
    cutEvent s (X+v.1) d (e+P)=cutEvent s X d e := by
  unfold cutEvent
  rw [cut_coordinate_shift h he d,cut_heading_shift h he]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨hd,hx⟩
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,hx⟩
    exact ⟨hd,by omega⟩

theorem cutWindow_shift {s : State} {T P : Nat} {v : Point} (h : HighwayFrom s T P v)
    (X : Int) (d : Bool) (N : Nat) :
    cutWindow s (T+P) N (X+v.1) d=(cutWindow s T N X d).map (·+P) := by
  unfold cutWindow
  rw [List.filter_map,List.filter_map,List.map_map]
  have he : ((List.range N).filter (cutEvent s (X+v.1) d ∘ (T+P+·))) =
      ((List.range N).filter (cutEvent s X d ∘ (T+·))) := by
    apply List.filter_congr
    intro i hi
    simp only [Function.comp_def]
    rw [show T+P+i=T+i+P by omega,cutEvent_shift h X d (by omega)]
  rw [he]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_def]
  omega

theorem cutTimes_of_clear_prefix (s : State) (T N : Nat) (X : Int) (d : Bool)
    (hc : ∀ j≤T, (run s j).pos.1<X) :
    cutTimes s (T+N) X d=cutWindow s T N X d := by
  unfold cutTimes cutWindow cutEvent
  rw [List.range_add,List.filter_append]
  have he : ((List.range T).filter
      (fun i => decide ((run s (i+1)).dir=cutDir d ∧ cutOf s i d=X)))=[] := by
    apply List.filter_eq_nil_iff.2
    intro i hi
    have htt := List.mem_range.1 hi
    have hm : cutOf s i d<X := by
      cases d
      · exact hc i (by omega)
      · exact hc (i+1) (by omega)
    have he : cutOf s i d≠X := by omega
    simp [he]
  rw [he,List.nil_append]

theorem all_far_cutTimes_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) {X : Int}
    (hclear : ∀ j≤T+P, (run s j).pos.1<X) (d : Bool) (N : Nat) :
    cutTimes s (T+P+N) (X+v.1) d =
      (cutTimes s (T+N) X d).map (·+P) := by
  rw [cutTimes_of_clear_prefix s (T+P) N (X+v.1) d (fun j hj => by have := hclear j hj; omega),
      cutTimes_of_clear_prefix s T N X d (fun j hj => hclear j (by omega))]
  exact cutWindow_shift h X d N

theorem all_far_eastEntries_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) {X : Int}
    (hclear : ∀ j≤T+P, (run s j).pos.1<X) (N : Nat) :
    eastEntries (X+v.1) s (T+P+N) =
      (eastEntries X s (T+N)).map (·+P) := by
  rw [east_is_times,east_is_times]
  exact all_far_cutTimes_shift h hm hclear true N

/-- Any returning excursion from a cut in a positively translating
tail takes strictly fewer steps than the full period. -/
theorem east_return_shorter_than_period {s : State} {T P u r : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) (ht : T≤u)
    (X : Int) (hr : (run s r).pos.1<X)
    (he : ∀ j, u≤j → j<r → X≤(run s j).pos.1) :
    r<u+P := by
  by_cases hc : r<u+P
  · exact hc
  · have h₀ := he (r-P) (by omega) (by omega)
    have hpo := congrArg Prod.fst (h (r-P) (by omega)).1
    change (run s (r-P+P)).pos.1=(run s (r-P)).pos.1+v.1 at hpo
    rw [show r-P+P=r by omega] at hpo
    omega

#print axioms cutWindow_shift
#print axioms all_far_cutTimes_shift
#print axioms all_far_eastEntries_shift
#print axioms east_return_shorter_than_period

def LastEastCrossing (s : State) (X : Int) (e : Nat) : Prop :=
  Crossing X s e ∧ ∀ j, e<j → East X (run s j)

theorem last_crossing_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) {e : Nat} (he : T≤e) {X : Int}
    (hl : LastEastCrossing s X e) : LastEastCrossing s (X+v.1) (e+P) := by
  obtain ⟨hc,hh⟩ := hl
  have h₀ := congrArg Prod.fst (h e he).1
  have h₁ := congrArg Prod.fst (h (e+1) (by omega)).1
  change (run s (e+P)).pos.1=(run s e).pos.1+v.1 at h₀
  change (run s (e+1+P)).pos.1=(run s (e+1)).pos.1+v.1 at h₁
  refine ⟨?_,?_⟩
  · unfold Crossing East at hc ⊢
    rw [show e+P+1=e+1+P by omega,h₁,h₀]
    omega
  · intro j hj
    have h₂ := congrArg Prod.fst (h (j-P) (by omega)).1
    have h₃ := hh (j-P) (by omega)
    unfold East at h₃ ⊢
    change (run s (j-P+P)).pos.1=(run s (j-P)).pos.1+v.1 at h₂
    rw [show j-P+P=j by omega] at h₂
    omega

private theorem first_time {p : Nat → Prop} {l u : Nat} (h : l≤u) (hu : p u) :
    ∃ r, l≤r ∧ r≤u ∧ p r ∧ ∀ i, l≤i → i<r → ¬p i := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hn : ∃ j, l≤j ∧ j<u ∧ p j
    · obtain ⟨j,hj,hj',hp⟩ := hn
      obtain ⟨r,hr,hr',hrp,hfirst⟩ := ih j hj' hj hp
      exact ⟨r,hr,by omega,hrp,hfirst⟩
    · exact ⟨u,h,Nat.le_refl _,hu,fun i h1 h2 hi => hn ⟨i,h1,h2,hi⟩⟩

/-- All launches preceding the final east entry return west within fewer
than P steps, starting the clock on their east entry state. -/
theorem earlier_crossing_returns_before_period {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) {X : Int}
    {a e : Nat} (ha : T≤a+1) (he : a<e)
    (hl : LastEastCrossing s X e) :
    ∃ r, a+1≤r ∧ r≤e ∧ r<a+1+P ∧ ¬East X (run s r) ∧
      ∀ j, a+1≤j → j<r → East X (run s j) := by
  obtain ⟨r,hr,hr',hw,hfirst⟩ := first_time (p:=fun j => ¬East X (run s j)) (by omega : a+1≤e) hl.1.1
  have heast (j : Nat) (hj : a+1≤j) (hj' : j<r) : East X (run s j) :=
    Classical.byContradiction (hfirst j hj hj')
  have hlt := east_return_shorter_than_period h hm hp ha X (Int.lt_of_not_ge hw) heast
  exact ⟨r,hr,hr',hlt,hw,heast⟩

#print axioms last_crossing_shift
#print axioms earlier_crossing_returns_before_period

/-- A cut event within a returning flight can only copy a previously
completed source event. This is an ordering constraint, not just a
bound on the total number of crossings. -/
theorem nested_cut_event_has_earlier_source {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) {X : Int}
    {a r j : Nat} (ha : T≤a+1) (hJ : T+P≤j) (hj : j<r)
    (hwest : ¬East X (run s r))
    (hf : ∀ i, a+1≤i → i<r → East X (run s i))
    {d : Bool} (he : cutEvent s (X+v.1) d j=true) :
    ∃ i<a, j=i+P ∧ cutEvent s X d i=true := by
  have hr := east_return_shorter_than_period h hm hp ha X (Int.lt_of_not_ge hwest) hf
  let i := j-P
  have heq : j=i+P := by dsimp [i]; omega
  have hI : T≤i := by dsimp [i]; omega
  have hlt : i<a := by dsimp [i]; omega
  refine ⟨i,hlt,heq,?_⟩
  rw [heq,cutEvent_shift h X d hI] at he
  exact he

#print axioms nested_cut_event_has_earlier_source

end LangtonsAnt.FreshPieces
