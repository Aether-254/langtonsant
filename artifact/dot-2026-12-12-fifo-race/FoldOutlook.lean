import FoldPlan

/-!
# Physical interpretation of a finite forecast

The first successful list coincides with an actual permanent
arrival. From that time onward the plan gives the primitive
translation and every positive translating law, including after
arbitrarily late restarts. Earlier list tests are all negative.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {X Y : Int} {B c t T P : Nat} {v : Point} {l : List Int}
  {z : Code.Plan}

theorem Snapshot.forecast (h : Snapshot s X Y l t) (hp : Code.forecast B l c=some z) :
    Complete s (X+z.entry) (Y+z.altitude) z.mark (t+z.offset) := by
  have g := Code.forecast_sound hp
  rw [g.altitude,g.mark,g.offset]
  exact h.progress g.works z.entry

theorem Snapshot.predict (h : Snapshot s X Y l t) (hp : Code.forecast B l c=some z) :
    HighwayFrom s (t+z.offset) z.period z.drift ∧ NoShorter s z.period :=
  (h.forecast hp).primitive (Code.forecast_sound hp).accepted (Code.forecast_sound hp).least

theorem Snapshot.classify (h : Snapshot s X Y l t) (hp : Code.forecast B l c=some z)
    (hT : t+z.offset≤T) (hP : 0<P) :
    HighwayFrom s T P v ↔ Multiple z.drift z.period v P := by
  have g := Code.forecast_sound hp
  rw [(h.forecast hp).all_translations g.accepted hT hP,primitive_tests g.accepted g.least]

theorem Snapshot.onset (h : Snapshot s X Y l t) (hp : Code.forecast B l c=some z)
    (j : Nat) : z.entry≤j ↔ ∃ w Q u, Fold.detects s (X+j) w Q u=true := by
  have g := Code.forecast_sound hp
  have hc := h.progress g.works j
  rw [g.first j]
  constructor
  · rintro ⟨w,Q,ht⟩
    exact ⟨w,Q,_,hc.snapshot.detects ht⟩
  rintro ⟨w,Q,u,hg⟩
  have he := (hc.unique (detects_sound hc.before hc.white hg).1).2.1
  have ht := (detects_iff.mp hg).2.2
  exact ⟨w,Q,by rwa [he]⟩

theorem Code.Verified.bounds (g : Code.Verified B l c z) :
    z.offset≤B*c ∧ 0<z.drift.1 ∧ z.drift.1.toNat≤c ∧
      0<z.period ∧ z.period≤B*c := by
  obtain ⟨hm,hp⟩ := test_positive g.accepted
  refine ⟨?_,hm,g.periodBound,hp,?_⟩
  · rw [g.offset]
    exact Nat.le_trans (elapsed_le _ _ _) (Nat.mul_le_mul_left B g.entryBound)
  exact Nat.le_trans (horizon_period g.accepted g.cutoff)
    (Nat.mul_le_mul_left B g.periodBound)

theorem Snapshot.eventual_forecast (h : Snapshot s X Y l t) :
    (∃ B c z, Code.forecast B l c=some z) ↔ LastEastCrossing s X (t-1) ∧
      ∃ (T P : Nat) (v : Point), 0<v.1 ∧ 0<P ∧ HighwayFrom s T P v := by
  rw [←h.eventual_iff]
  constructor
  · rintro ⟨B,_,_,hp⟩
    exact ⟨B,(Code.forecast_sound hp).works⟩
  rintro ⟨B,hp⟩
  exact ⟨B,deadline B,(Code.forecast_iff (Nat.le_refl _)).mpr hp⟩

#print axioms Snapshot.forecast
#print axioms Snapshot.predict
#print axioms Snapshot.classify
#print axioms Snapshot.onset
#print axioms Code.Verified.bounds
#print axioms Snapshot.eventual_forecast

end LangtonsAnt.FreshPieces.Fold
