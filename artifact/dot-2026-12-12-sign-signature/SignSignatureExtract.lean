import SignSignatureBuild

/-!
# Verified extraction and exact laws for all starts and lags

The extraction failure case rejects just the proposed witness.
A success supplies one reduced signature, independent of the
choice of positive period, start and drift.
-/

namespace LangtonsAnt.SignTrace.Signature

def extract (f : FiniteState) (U P : Nat) (w : Point) : Option Profile :=
  if 0<P ∧ Oblique.Footprint.check f U P w=true then some (build f U P w) else none

variable {f : FiniteState} {U P T Q j : Nat} {w v : Point} {r : Profile} {d : Int}

theorem extract_iff :
    extract f U P w=some r ↔ 0<P ∧ HighwayFrom f.toState U P w ∧ Certified f r := by
  rw [extract]
  split
  · rename_i hh
    obtain ⟨hp,he⟩ := hh
    have h := (Oblique.Footprint.check_iff hp).mp he
    have hb := certified h hp
    constructor
    · intro hr
      exact ⟨hp,h,Option.some.inj hr ▸ hb⟩
    rintro ⟨_,_,hr⟩
    exact congrArg some (unique hb hr)
  rename_i hn
  constructor
  · intro he
    contradiction
  rintro ⟨hp,h,_⟩
  exact (hn ⟨hp,(Oblique.Footprint.check_iff hp).mpr h⟩).elim

theorem rejected :
    extract f U P w=none ↔ ¬(0<P ∧ HighwayFrom f.toState U P w) := by
  constructor
  · rintro he ⟨hp,h⟩
    have hh := extract_iff.mpr ⟨hp,h,certified h hp⟩
    rw [he] at hh
    contradiction
  intro hn
  cases he : extract f U P w with
  | none => rfl
  | some r =>
    obtain ⟨hp,h,_⟩ := extract_iff.mp he
    exact (hn ⟨hp,h⟩).elim

theorem exists_output :
    (∃ U P w, extract f U P w=some r) ↔ Certified f r := by
  constructor
  · rintro ⟨U,P,w,h⟩
    exact (extract_iff.mp h).2.2
  intro hr
  exact ⟨_,_,_,extract_iff.mpr ⟨hr.clock.motion.pos,hr.clock.motion.shift,hr⟩⟩

theorem last_iff (hr : Certified f r) :
    r.L=j+1 ↔ (f.run j).pos∈f.black ∧ ∀ k, j<k → (f.run k).pos∉f.black := by
  have h := hr.clock.motion
  rw [←cutoff_eq h.shift h.pos hr.clock]
  exact exact_last h.shift h.pos

theorem absent_iff (hr : Certified f r) :
    r.L=0 ↔ ∀ j, (f.run j).pos∉f.black := by
  have h := hr.clock.motion
  rw [←cutoff_eq h.shift h.pos hr.clock]
  exact missed h.shift h.pos

theorem status (hr : Certified f r) :
    0<r.p ∧ r.v≠(0,0) ∧ 8≤r.d ∧ r.d≤r.p ∧ r.p%2=0 ∧ Onset.Fork r.u r.a r.L := by
  have hp := hr.clock.motion.pos
  obtain ⟨hb,hl,he⟩ := AffineCheck.arithmetic hp hr.step
  exact ⟨hp,hr.clock.motion.shift.drift_ne_zero hp,hb,hl,he,Onset.shape hr.clock⟩

theorem translation (hr : Certified f r) :
    HighwayFrom f.toState T Q v ↔ (Q=0 ∧ v=(0,0)) ∨
      r.u≤T ∧ ∃ k : Nat, 0<k ∧ Q=r.p*k ∧ v=Oblique.Clock.times r.v k :=
  hr.clock.motion.translation_iff

theorem affine (hr : Certified f r) :
    Affine f.toState T Q d ↔ (Q=0 ∧ d=0) ∨
      r.a≤T ∧ ∃ k : Nat, 0<k ∧ Q=r.p*k ∧ d=(k:Int)*r.d := by
  constructor
  · intro hd
    by_cases hq : Q=0
    · subst Q
      exact Or.inl ⟨rfl,AffineCheck.at_zero.mp hd⟩
    obtain ⟨ha,_,k,hk⟩ := Onset.earliest hr.clock (by omega) hd
    have hpos : 0<k := by cases k with
      | zero => simp_all
      | succ k => omega
    refine Or.inr ⟨ha,k,hpos,hk,?_⟩
    subst Q
    exact (AffineCheck.unique hd).symm.trans
      (AffineCheck.unique (AffineCheck.later (AffineCheck.scale hr.step k) ha))
  rintro (⟨rfl,rfl⟩|⟨ha,k,_,rfl,rfl⟩)
  · exact AffineCheck.at_zero.mpr rfl
  exact AffineCheck.later (AffineCheck.scale hr.step k) ha

end LangtonsAnt.SignTrace.Signature
