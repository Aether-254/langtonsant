import RippleTimings
import RippleStandard

/-!
# A necessary periodicity test from first visits alone

Matching the 22 standard first-visit phases does not assert equality
of read colors. If reads do repeat, their period has to be a multiple
of 104. Any nonstandard translating example with that first-visit
schedule would thus need period at least 208.
-/
namespace LangtonsAnt.Ripple.Fibre

def Profile (a : State) (T : Nat) : Prop :=
  ∀ k j : Nat, j<104 → (Fresh a (T+104*k+j) ↔ 86+j ∈ Garden.timetable)

variable {a b : State} {U V T P K : Nat} {v : Point}

theorem eventual_profile (h : EventuallyStandard a) : ∃ T, Profile a T :=
  standard_profile h

theorem forecast : Profile a T ↔ ∀ i, (Fresh a (T+i) ↔ Fresh Garden.stem (86+i)) := by
  constructor
  · intro h i
    obtain ⟨k,j,hj,rfl⟩ : ∃ k j, j<104 ∧ i=104*k+j :=
      ⟨i/104,i%104,by omega,by omega⟩
    rw [←Nat.add_assoc,h k j hj,show 86+(104*k+j)=86+j+104*k by omega,
      repeats _ (by omega),hits _ (by omega) (by omega)]
  · intro h k j hj
    rw [Nat.add_assoc,h,show 86+(104*k+j)=86+j+104*k by omega,
      repeats _ (by omega),hits _ (by omega) (by omega)]

theorem gain_transport (h : ∀ i, Fresh a (U+i) ↔ Fresh b (V+i))
    (hg : Grows (volume b) P K) : Grows (volume a) P K := by
  obtain ⟨M,hM⟩ := hg
  refine ⟨U+M,?_⟩
  intro n hn
  obtain ⟨i,rfl⟩ : ∃ i,n=U+i := ⟨n-U,by omega⟩
  suffices volume a (U+i+P)+volume b (V+i)=volume a (U+i)+volume b (V+i+P) by
    rw [hM (V+i) (by omega)] at this
    omega
  clear hM
  induction P with
  | zero => simp
  | succ d ih =>
    have ht := matched (h (i+d))
    rw [←Nat.add_assoc U,←Nat.add_assoc V] at ht
    rw [show U+i+d.succ=U+i+d+1 by omega,show V+i+d.succ=V+i+d+1 by omega]
    omega

theorem Profile.growth (h : Profile a T) :
    Grows (volume a) P K ↔ ∃ k, P=104*k ∧ K=22*k := by
  have hh := forecast.mp h
  constructor
  · intro hP
    exact ⟨_,period_multiple (gain_transport (a:=Garden.stem) (U:=86)
      (b:=a) (V:=T) (fun i => (hh i).symm) hP)⟩
  · rintro ⟨k,rfl,rfl⟩
    exact gain_transport hh (whole.multiply k)

theorem Profile.periods (h : Profile a T) : Beat a P ↔ 104∣P := by
  rw [beat_iff]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨k,hp,_⟩ := h.growth.mp hK
    exact ⟨k,hp⟩
  · rintro ⟨k,rfl⟩
    exact ⟨22*k,h.growth.mpr ⟨k,rfl,rfl⟩⟩

theorem Profile.reads (h : Profile a T)
    (hr : ∀ n, U≤n → readColor a (n+P)=readColor a n) : 104∣P := by
  obtain ⟨_,hg⟩ := translated hr
  exact h.periods.mp hg.beat

theorem Profile.physical (h : Profile a T) (hr : HighwayFrom a U P v) :
    104∣P := h.reads (U:=U) (fun _ hn => hr.reads_periodic hn)

theorem Profile.short (h : Profile a T) (hf : FiniteSupport a.board)
    (hp : 0<P) (hu : P<208) (hr : ∀ n, U≤n → readColor a (n+P)=readColor a n) :
    EventuallyStandard a := by
  have := h.reads hr
  have he : P=104 := by omega
  subst P
  exact (Period104Certified.standard_iff_periodic_reads hf).mpr ⟨U,hr⟩

theorem Profile.escape (h : Profile a T) (hf : FiniteSupport a.board)
    (hn : ¬EventuallyStandard a) (hp : 0<P) (hr : HighwayFrom a U P v) :
    208≤P ∧ 104∣P := by
  refine ⟨?_,h.physical hr⟩
  apply Nat.le_of_not_lt
  exact fun hu => hn (h.short hf hp hu (U:=U) (fun _ hi => hr.reads_periodic hi))

end LangtonsAnt.Ripple.Fibre
