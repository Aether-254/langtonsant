import ReturnMatch

/-!
# A primitive record mask forces every translating period to be stride-aligned
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord Span

/-- Primitivity refers to the literal proposed cyclic mask, not its witness. -/
def Primitive (l : List Bool) := LeastReadPeriod l.length (atBit l)

variable {s : State} {v : View} {l : List Bool} {T R U q : Nat}

theorem cyclic (l : List Bool) : ReadPeriod l.length (atBit l) := by
  intro n
  rw [atBit,atBit,Nat.add_mod_right]

theorem word_of_late (h : Pattern v T l) (hq : 0<l.length)
    (he : SignalCycle v.s v.a v.b v.c v.d U R) : ReadPeriod R (atBit l) := by
  apply RootTail.period_of_eventual_period hq (cyclic l) (N:=U)
  intro i hi
  change l[(i+R)%l.length]?.getD false=l[i%l.length]?.getD false
  rw [←h,←h,←Nat.add_assoc]
  exact he _ (by omega)

theorem late_of_word (h : Pattern v T l) (he : ReadPeriod R (atBit l)) :
    SignalCycle v.s v.a v.b v.c v.d T R := by
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  change lamp v _=lamp v _
  rw [Nat.add_assoc,h,h]
  exact he i

theorem Primitive.period (hp : Primitive l) (h : Pattern v T l) :
    (∃ u, SignalCycle v.s v.a v.b v.c v.d u R) ↔ l.length∣R := by
  constructor
  · rintro ⟨u,he⟩
    exact LeastReadPeriod.dvd hp (word_of_late h hp.1 he)
  intro hd
  exact ⟨T,late_of_word h ((cyclic l).of_dvd hd)⟩

theorem stride_dvd (he : R%2=0) (hq : q∣R) : 2*half q∣R := by
  unfold half
  split
  · next hh => rwa [show 2*(q/2)=q by omega]
  next hh =>
    obtain ⟨r,rfl⟩ := hq
    have hq' : q%2=1 := by omega
    rw [Nat.mul_mod,hq',Nat.one_mul,Nat.mod_mod] at he
    refine ⟨r/2,?_⟩
    rw [Nat.mul_comm 2 q,Nat.mul_assoc,show 2*(r/2)=r by omega]

theorem Primitive.aligned (hp : Primitive l) (h : Pattern v T l) (hr : Echo v.s R) :
    2*half l.length∣R := by
  obtain ⟨_,_,hh⟩ := echo_iff.mp hr
  obtain ⟨u,_,he,_⟩ := event_schedule hh v.a v.b v.c v.d
  exact stride_dvd hr.even ((hp.period h).mp ⟨u,he⟩)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.cyclic
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.word_of_late
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.late_of_word
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Primitive.period
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.stride_dvd
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Primitive.aligned
