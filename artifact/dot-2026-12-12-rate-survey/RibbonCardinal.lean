import RibbonBounds

/-!
# Exact costs of absolute forecasting and of recovering eventual drift alone
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

theorem Forecasts.direction {s : State} {T : Nat} {b : Beacon}
    (h : Forecasts s T b) : b.heading=(run s T).dir :=
  congrArg Prod.snd (h.trajectory 0)

namespace Survey

theorem accepted (proof : Plans) {s : State} {a b c d : Int} {t : Nat} {small : Bool}
    (hs : InkRectangle s a b c d) (hh : accepts small s a b c d t) :
    Forecasts s (portal small t) (readSurvey s a b c d (portal small t)) := by
  cases small
  · exact Probe.bare_survey proof hs hh
  exact Probe.compact_survey proof hs hh.1 hh.2

/-- The time, absolute historical frame at the portal, and all untagged
record bits are free. An additional symbol may take k values. K is an
arbitrary lower bound on the start of a successful test. -/
def CanForecast (small : Bool) (K k : Nat) : Prop :=
  ∃ g : Nat → Survey → (Nat → Bool) → Fin k → Beacon,
    ∀ (s : State) (a b c d : Int) (t : Nat), K≤t →
      InkRectangle s a b c d → accepts small s a b c d t →
      ∃ i, Forecasts s (portal small t)
        (g t (survey s a b c d (portal small t)) (record s a b c d) i)

theorem forecast_count (proof : Plans) (small : Bool) (K k : Nat) :
    CanForecast small K k ↔ 4≤k := by
  constructor
  · rintro ⟨g,hg⟩
    refine heading_cost (K:=K) (small:=small) (k:=k)
      (fun t f w i => (g t f w i).heading) ?_
    intro s a b c d t ht hs hh
    obtain ⟨i,hi⟩ := hg s a b c d t ht hs hh
    exact ⟨i,hi.direction⟩
  intro hk
  let shrink : Fin k → Fin 4 := fun i => ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  have he (i : Fin 4) : shrink (i.castLE hk)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨fun _ f _ i => f.recover (shrink i),?_⟩
  intro s a b c d t _ hs hh
  let tag := (survey s a b c d (portal small t-1)).stamp
  refine ⟨tag.castLE hk,?_⟩
  dsimp only
  rw [he]
  exact accepted proof hs hh

/-- Only the 104-step displacement on some later tail, without the
trajectory or its phase. The cutoff itself need not be computed. -/
def CanDrift (small : Bool) (K k : Nat) : Prop :=
  ∃ g : Nat → Survey → (Nat → Bool) → Fin k → Point,
    ∀ (s : State) (a b c d : Int) (t : Nat), K≤t →
      InkRectangle s a b c d → accepts small s a b c d t →
      ∃ i U, HighwayFrom s U 104
        (g t (survey s a b c d (portal small t)) (record s a b c d) i)

private def compass (v : Point) : Direction :=
  if 0<v.1 then (if 0<v.2 then .east else .south)
  else (if 0<v.2 then .north else .west)

private theorem compass_drift (q : Direction) : compass (drift q)=q := by cases q <;> decide

private theorem same_move {s : State} {T U : Nat} {v z : Point}
    (hv : HighwayFrom s T 104 v) (hz : HighwayFrom s U 104 z) : v=z := by
  have he := (hv (T+U) (by omega)).1.symm.trans (hz (T+U) (by omega)).1
  rw [Prod.mk.injEq] at he
  exact Prod.ext (by omega) (by omega)

theorem drift_count (proof : Plans) (small : Bool) (K k : Nat) :
    CanDrift small K k ↔ 4≤k := by
  constructor
  · rintro ⟨g,hg⟩
    refine heading_cost (K:=K) (small:=small) (k:=k)
      (fun t f w i => compass (g t f w i)) ?_
    intro s a b c d t ht hs hh
    obtain ⟨i,U,hi⟩ := hg s a b c d t ht hs hh
    have hm := accepted proof hs hh
    refine ⟨i,?_⟩
    rw [same_move hi hm.highway,Beacon.velocity,compass_drift,hm.direction]
  intro hk
  obtain ⟨g,hg⟩ := (forecast_count proof small K k).mpr hk
  refine ⟨fun t f w i => (g t f w i).velocity,?_⟩
  intro s a b c d t ht hs hh
  obtain ⟨i,hi⟩ := hg s a b c d t ht hs hh
  exact ⟨i,_,hi.highway⟩

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Forecasts.direction
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.accepted
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.forecast_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.drift_count
