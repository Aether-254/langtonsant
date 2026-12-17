import WheelCatalog

/-!
# The exact periodic limit language of a translating trajectory
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

variable {s : State} {w f : Nat → Bool} {v : Point} {P T : Nat}

theorem language (hh : PeriodicTail s) (hg : Common s f) (hc : Cycle f P)
    (hp : 0<P) (he : P%2=0) : Member s w ↔ w ∈ catalogue f P := by
  rw [in_catalogue]
  constructor
  · intro h
    by_cases ho : Nonempty w
    · exact .inr (find_name hh hg hc hp h ho)
    left
    funext i
    exact Bool.eq_false_iff.mpr (fun hb => ho ⟨i,hb⟩)
  rintro (rfl|⟨m,j,_,rfl⟩)
  · exact ⟨zero_limit s,P,hp,fun _ => rfl⟩
  exact ⟨view_limit hg m j,P,hp,view_cycle hc he m j⟩

theorem inherited (hh : PeriodicTail s) (hg : Common s f) (hc : Cycle f P)
    (hp : 0<P) (he : P%2=0) (h : Member s w) : Cycle w P := by
  rcases in_catalogue.mp ((language hh hg hc hp he).mp h) with rfl | ⟨m,j,_,rfl⟩
  · exact fun _ => rfl
  exact view_cycle hc he m j

theorem orbit (hh : HighwayFrom s T P v) (hp : 0<P) (p : Box) :
    ∃ U, ∀ t≥U,
      let f := fun i => bit s p (t+i)
      ∀ w, Member s w ↔ w ∈ catalogue f P := by
  obtain ⟨U,_,he,_⟩ := event_schedule hh p.a p.b p.c p.d
  refine ⟨U,fun t ht => ?_⟩
  let f := fun i => bit s p (t+i)
  have hg : Common s f := ⟨p,t,fun _ => rfl⟩
  have hc : Cycle f P := by
    intro i
    dsimp only [f]
    rw [←Nat.add_assoc]
    exact he _ (by omega)
  exact fun _ => language ⟨T,P,v,hp,hh⟩ hg hc hp (even hh)

theorem physical_period (hh : HighwayFrom s T P v) (hp : 0<P)
    (h : Member s w) : Cycle w P := by
  obtain ⟨u,_,he,_⟩ := event_schedule hh 0 0 0 0
  let z : Box := ⟨0,0,0,0⟩
  let f := fun i => bit s z (u+i)
  have hg : Common s f := ⟨z,u,fun _ => rfl⟩
  have hc : Cycle f P := by
    intro i
    dsimp only [f]
    rw [←Nat.add_assoc]
    exact he _ (by omega)
  exact inherited ⟨T,P,v,hp,hh⟩ hg hc hp (even hh) h

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.language
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.inherited
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.orbit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.physical_period
