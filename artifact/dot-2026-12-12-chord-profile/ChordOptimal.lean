import ChordProfile

/-!
# First and optimal strips on a verified translating orbit
-/
namespace LangtonsAnt.Oblique.Chord

def Track.first (p : Band → Bool) : Track → Nat → Option Nat
  | .final r,k => if p r then some k else none
  | .earlier r c,k => if p r then some k else c.first p (k+1)

theorem Track.first_iff (c : Track) (p : Band → Bool) (k T : Nat) :
    (∃ j, c.first p k=some j ∧ j≤T) ↔ ∃ i, k+i≤T ∧ p (c.get i)=true := by
  induction c generalizing k with
  | final r =>
    by_cases h : p r=true
    · constructor
      · rintro ⟨j,hj,hj'⟩
        rw [first,ite_eq_left h] at hj
        exact ⟨0,by have := Option.some.inj hj;omega,h⟩
      · rintro ⟨i,hi,_⟩
        exact ⟨k,by rw [first,ite_eq_left h],by omega⟩
    · simp only [first,ite_eq_right h,get]
      exact ⟨by rintro ⟨_,he,_⟩;contradiction,by rintro ⟨_,_,he⟩;exact (h he).elim⟩
  | earlier r c ih =>
    by_cases h : p r=true
    · constructor
      · rintro ⟨j,hj,hj'⟩
        rw [first,ite_eq_left h] at hj
        exact ⟨0,by have := Option.some.inj hj;omega,h⟩
      · rintro ⟨i,hi,_⟩
        exact ⟨k,by rw [first,ite_eq_left h],by omega⟩
    · simp only [first,ite_eq_right h,ih]
      constructor
      · rintro ⟨i,hi,he⟩
        exact ⟨i+1,by omega,he⟩
      · rintro ⟨(_|i),hi,he⟩
        · exact (h he).elim
        · exact ⟨i,by omega,he⟩

def Profile.first (c : Profile) (α β : Nat) : Option Nat :=
  c.values.first (fun r => decide (0<c.scale ∧ β*r.span≤α*c.scale)) 0

variable {s : State} {f : FiniteState} {T t P α β k : Nat} {v : Point}

theorem Strip.later (h : Strip s T α β) (ht : T≤k) : Strip s k α β := by
  rcases h with ⟨a,b,W,B,ha,hb,hw,h⟩|⟨a,b,W,B,ha,hb,hw,h⟩
  · exact .inl ⟨a,b,W,B,ha,hb,hw,fun i hi => h i (by omega)⟩
  · exact .inr ⟨a,b,W,B,ha,hb,hw,fun i hi => h i (by omega)⟩

theorem first_iff (hβ : 0<β) (hp : 0<P) (hh : HighwayFrom f.toState t P v) :
    (∃ j, (profile f t P v).first α β=some j ∧ j≤T) ↔ Strip f.toState T α β := by
  unfold Profile.first
  rw [Track.first_iff]
  simp only [Nat.zero_add,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ((profile_iff (T:=i) hβ hp hh).mpr h).later hi
  · intro h
    exact ⟨T,by omega,(profile_iff hβ hp hh).mp h⟩

theorem eventual_iff (hβ : 0<β) (hp : 0<P) (hh : HighwayFrom f.toState t P v) :
    (∃ T, Strip f.toState T α β) ↔ (profile f t P v).passes t α β := by
  constructor
  · rintro ⟨T,h⟩
    have hs := (profile_iff hβ hp hh).mp (h.later (Nat.le_add_right T t))
    unfold Profile.passes at *
    rw [profile_stable (Nat.le_add_left t T)] at hs
    exact hs
  · exact fun h => ⟨t,(profile_iff hβ hp hh).mpr h⟩

theorem first_none (hβ : 0<β) (hp : 0<P) (hh : HighwayFrom f.toState t P v) :
    (profile f t P v).first α β=none ↔ ¬∃ T, Strip f.toState T α β := by
  constructor
  · rintro hn ⟨T,h⟩
    obtain ⟨k,hk,_⟩ := (first_iff hβ hp hh).mpr h
    rw [hn] at hk;contradiction
  · intro h
    cases he : (profile f t P v).first α β with
    | none => rfl
    | some j => exact (h ⟨j,(first_iff hβ hp hh).mp ⟨j,he,by omega⟩⟩).elim

theorem first_some (hβ : 0<β) (hp : 0<P) (hh : HighwayFrom f.toState t P v)
    (hk : (profile f t P v).first α β=some k) :
    k≤t ∧ ∀ T, Strip f.toState T α β ↔ k≤T := by
  have he (T : Nat) : Strip f.toState T α β ↔ k≤T := by
    rw [←first_iff hβ hp hh,hk]
    simp
  have h := (he k).mpr (Nat.le_refl k)
  have ht := (eventual_iff hβ hp hh).mp ⟨k,h⟩
  exact ⟨(he t).mp ((profile_iff hβ hp hh).mpr ht),he⟩

def Minimum (s : State) (T w d : Nat) : Prop :=
  0<d ∧ Strip s T w d ∧ ∀ α β : Nat, 0<β → (Strip s T α β ↔ β*w≤α*d)

theorem minimum (hp : 0<P) (hh : HighwayFrom f.toState t P v)
    (h : 0<(profile f t P v).scale) (T : Nat) :
    Minimum f.toState T ((profile f t P v).cost T) (profile f t P v).scale := by
  refine ⟨h,(profile_iff h hp hh).mpr ⟨h,Nat.le_of_eq (Nat.mul_comm _ _)⟩,
    fun α β hβ => ?_⟩
  rw [profile_iff hβ hp hh,Profile.passes,and_iff_right h]

theorem minimum_tail (hp : 0<P) (hh : HighwayFrom f.toState t P v)
    (h : 0<(profile f t P v).scale) :
    ∃ j, (profile f t P v).first ((profile f t P v).cost t) (profile f t P v).scale = some j ∧
      j≤t ∧ ∀ T, ((profile f t P v).cost T=(profile f t P v).cost t ↔ j≤T) := by
  let c := profile f t P v
  have he := (minimum hp hh h t).2.1
  obtain ⟨j,hj,hjt⟩ := (first_iff h hp hh).mpr he
  refine ⟨j,hj,hjt,fun T => ?_⟩
  have hT := (minimum hp hh h T).2.1
  have hw := (eventual_iff h hp hh).mp ⟨T,hT⟩
  have hl : c.cost t ≤ c.cost T := by
    have hh₀ := hw.2
    rw [Nat.mul_comm] at hh₀
    exact Nat.le_of_mul_le_mul_right hh₀ h
  have hk := (first_some h hp hh hj).2 T
  rw [←hk,profile_iff h hp hh, Profile.passes,and_iff_right h,Nat.mul_comm]
  change c.cost T = c.cost t ↔ c.cost T*c.scale≤c.cost t*c.scale
  constructor
  · intro e;rw [e];exact Nat.le_refl _
  · intro e
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right e h) hl

theorem verified_return (h : verify f T α β (.accepts t P)=true) :
    0<P ∧ HighwayFrom f.toState t P (offset f t P) := by
  simp only [verify,yes,positive,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hp,_⟩,hc⟩,_⟩|⟨⟨⟨hp,_⟩,hc⟩,_⟩
  · exact ⟨hp,Footprint.check_any.mp hc⟩
  · have hr := Footprint.check_any.mp hc
    rw [FiniteState.toState_rotate] at hr
    have hh := hr.rotate (inverseRotation .east)
    rw [rotateState_inverse] at hh
    refine ⟨hp,?_⟩
    rw [offset_eq hh]
    exact hh

/-- If no strip meets the supplied price limit, return none.
Otherwise return its exact minimum (not necessarily reduced). -/
def optimize (f : FiniteState) (T α β : Nat) (hβ : 0<β) : Option (Nat × Nat) :=
  match solve f T α β hβ with
  | .rejects _ _ _ => none
  | .accepts t P =>
    let c := profile f t P (offset f t P)
    some (c.cost T,c.scale)

theorem optimize_none (f : FiniteState) (T α β : Nat) (hβ : 0<β) :
    optimize f T α β hβ=none ↔ ¬Strip f.toState T α β := by
  rw [←solve_iff f T α β hβ]
  unfold optimize
  cases solve f T α β hβ <;> simp [Answer.verdict]

theorem optimize_some (hβ : 0<β) {w d : Nat} (h : optimize f T α β hβ=some (w,d)) :
    Minimum f.toState T w d ∧ β*w≤α*d := by
  have hv := verified f T α β hβ
  unfold optimize at h
  cases he : solve f T α β hβ with
  | rejects i j k => rw [he] at h;contradiction
  | accepts t P =>
    rw [he] at h hv
    obtain ⟨hp,hh⟩ := verified_return hv
    have hs := (verify_sound hβ hv).mp rfl
    have ha := (profile_iff hβ hp hh).mp hs
    cases Option.some.inj h
    exact ⟨minimum hp hh ha.1 T,ha.2⟩

#print axioms first_iff
#print axioms first_some
#print axioms first_none
#print axioms eventual_iff
#print axioms minimum
#print axioms minimum_tail
#print axioms verified_return
#print axioms optimize_none
#print axioms optimize_some

#eval optimize finiteBlank 0 1 1 (by decide)
#eval let c := profile highwaySeed 0 104 (-2,-2)
      (c.cost 0,c.scale,c.first 10 1,c.first 9 1)
#eval let c := profile (highwaySeed.rotate .east) 7 104 (-2,2)
      (c.cost 333,c.scale,c.first 30 3,c.first 99 10)

end LangtonsAnt.Oblique.Chord
